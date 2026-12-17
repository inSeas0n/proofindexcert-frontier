"""ctypes bridge to the compiled zero-dep C++20/AVX-512 native DLL.

Provides automatic portable fallback when the native DLL is unavailable (e.g., on
non-Windows CI hosts before compilation), while supporting strict ``require_native=True``
mode for 3-way semantic-fidelity parity and AVX-512 benchmarks.
"""

from __future__ import annotations

import ctypes
import hashlib
import os
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from proofindexcert.ir import (
    MASK64,
    TAG_DAG_REPO_FOLD,
    DeclNode,
    LevelOrderedHashBatch,
    ProofIndexCertError,
    ThmExpr,
    hash_expr,
    merkle_node_hash,
    mix2,
    pack_exprs_level_ordered,
    splitmix64,
)

PIC_FLAG_COMPILED_CLEAN = 0x01
PIC_FLAG_SPEC_ALIGNED = 0x02
PIC_FLAG_UPSTREAMS_FROZEN = 0x04
PIC_FLAG_CASCADE_CLEAN = 0x08


class _PicDedupStatsC(ctypes.Structure):
    _fields_ = [
        ("total_count", ctypes.c_uint32),
        ("unique_count", ctypes.c_uint32),
        ("duplicate_clusters", ctypes.c_uint32),
        ("duplicate_theorems", ctypes.c_uint32),
        ("max_cluster_size", ctypes.c_uint32),
        ("hash_probes", ctypes.c_uint32),
        ("bucket_digest", ctypes.c_uint64),
    ]


class _PicDagSummaryC(ctypes.Structure):
    _fields_ = [
        ("num_nodes", ctypes.c_uint32),
        ("num_edges", ctypes.c_uint32),
        ("is_acyclic", ctypes.c_uint8),
        ("all_upstreams_frozen_matched", ctypes.c_uint8),
        ("all_compiled_clean", ctypes.c_uint8),
        ("all_semantically_aligned", ctypes.c_uint8),
        ("unaligned_count", ctypes.c_uint32),
        ("drift_or_unfrozen_count", ctypes.c_uint32),
        ("missing_upstream_count", ctypes.c_uint32),
        ("cycle_node_count", ctypes.c_uint32),
        ("repo_merkle_digest", ctypes.c_uint64),
    ]


@dataclass(frozen=True, slots=True)
class DedupBucketResult:
    """Result of deterministic duplicate-theorem bucketing."""

    total_count: int
    unique_count: int
    duplicate_clusters: int
    duplicate_theorems: int
    max_cluster_size: int
    hash_probes: int
    bucket_digest: int
    cluster_ids: list[int] | None = None


@dataclass(frozen=True, slots=True)
class NativeDagResult:
    """Result of topological rank, frozen-upstream & Merkle-hash DAG verification."""

    num_nodes: int
    num_edges: int
    is_acyclic: bool
    all_upstreams_frozen_matched: bool
    all_compiled_clean: bool
    all_semantically_aligned: bool
    unaligned_count: int
    drift_or_unfrozen_count: int
    missing_upstream_count: int
    cycle_node_count: int
    repo_merkle_digest: int
    merkle_hashes: list[int]
    topo_ranks: list[int]
    node_flags: list[int]


def default_dll_path() -> Path:
    """Resolve the default native library path relative to the repository root."""
    env_override = os.environ.get("PROOFINDEXCERT_NATIVE_LIB")
    if env_override:
        return Path(env_override)
    repo_root = Path(__file__).resolve().parents[2]
    ext = ".dll" if os.name == "nt" else (".dylib" if os.uname().sysname == "Darwin" else ".so")
    return repo_root / "artifacts" / "build" / f"proofindexcert_avx512{ext}"


class NativeBridge:
    """Typed ctypes wrapper around ``proofindexcert_avx512.{dll,so,dylib}``."""

    def __init__(self, lib_path: Path | None = None, *, require_native: bool = False) -> None:
        self.lib_path = lib_path if lib_path is not None else default_dll_path()
        self._lib: ctypes.CDLL | None = None
        if self.lib_path.is_file():
            lib = ctypes.CDLL(str(self.lib_path))
            self._configure_signatures(lib)
            self._lib = lib
        elif require_native:
            raise ProofIndexCertError(f"Required native library not found at {self.lib_path}")

    @staticmethod
    def _configure_signatures(lib: ctypes.CDLL) -> None:
        u64_p = ctypes.POINTER(ctypes.c_uint64)
        u32_p = ctypes.POINTER(ctypes.c_uint32)
        u8_p = ctypes.POINTER(ctypes.c_uint8)

        lib.pic_has_avx512f.argtypes = []
        lib.pic_has_avx512f.restype = ctypes.c_int32

        lib.pic_splitmix64_scalar.argtypes = [ctypes.c_uint64]
        lib.pic_splitmix64_scalar.restype = ctypes.c_uint64

        lib.pic_mix2_scalar.argtypes = [ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64]
        lib.pic_mix2_scalar.restype = ctypes.c_uint64

        batch_args = [
            ctypes.c_uint32,
            ctypes.c_uint32,
            ctypes.c_uint32,
            u32_p,
            u64_p,
            u64_p,
            u64_p,
            ctypes.c_uint32,
            u32_p,
            u64_p,
            u64_p,
        ]
        lib.pic_canonical_hash_batch_avx512.argtypes = batch_args
        lib.pic_canonical_hash_batch_avx512.restype = ctypes.c_int32
        lib.pic_canonical_hash_batch_scalar.argtypes = batch_args
        lib.pic_canonical_hash_batch_scalar.restype = ctypes.c_int32

        dedup_args = [u64_p, ctypes.c_uint32, u32_p, ctypes.POINTER(_PicDedupStatsC)]
        lib.pic_dedup_buckets_avx512.argtypes = dedup_args
        lib.pic_dedup_buckets_avx512.restype = ctypes.c_int32
        lib.pic_dedup_buckets_scalar.argtypes = dedup_args
        lib.pic_dedup_buckets_scalar.restype = ctypes.c_int32

        dag_args = [
            ctypes.c_uint32,
            u32_p,
            u8_p,
            u64_p,
            u64_p,
            u8_p,
            u32_p,
            u32_p,
            u32_p,
            u64_p,
            u64_p,
            u32_p,
            u8_p,
            ctypes.POINTER(_PicDagSummaryC),
        ]
        lib.pic_verify_repo_dag_avx512.argtypes = dag_args
        lib.pic_verify_repo_dag_avx512.restype = ctypes.c_int32
        lib.pic_verify_repo_dag_scalar.argtypes = dag_args
        lib.pic_verify_repo_dag_scalar.restype = ctypes.c_int32

        lib.pic_sha256_canonical.argtypes = [u8_p, ctypes.c_size_t, u8_p]
        lib.pic_sha256_canonical.restype = ctypes.c_int32

        lib.pic_sha256_hex.argtypes = [u8_p, ctypes.c_size_t, ctypes.c_char_p]
        lib.pic_sha256_hex.restype = ctypes.c_int32

    @property
    def is_loaded(self) -> bool:
        return self._lib is not None

    def has_avx512f(self) -> bool:
        if self._lib is None:
            return False
        return bool(self._lib.pic_has_avx512f())

    def splitmix64(self, x: int) -> int:
        if self._lib is None:
            return splitmix64(x)
        return int(self._lib.pic_splitmix64_scalar(x & MASK64))

    def mix2(self, tag: int, a: int, b: int) -> int:
        if self._lib is None:
            return mix2(tag, a, b)
        return int(self._lib.pic_mix2_scalar(tag & MASK64, a & MASK64, b & MASK64))

    def sha256_hex(self, data: bytes) -> str:
        if self._lib is None:
            return hashlib.sha256(data).hexdigest()
        buf = (ctypes.c_uint8 * len(data)).from_buffer_copy(data) if data else None
        out = ctypes.create_string_buffer(65)
        rc = self._lib.pic_sha256_hex(buf, len(data), out)
        if rc != 0:
            raise ProofIndexCertError(f"pic_sha256_hex failed with rc={rc}")
        return bytes(out.value).decode("ascii")

    def prepare_batch_buffers(self, batch: LevelOrderedHashBatch) -> dict[str, Any]:
        """Pre-allocate ctypes arrays for zero-overhead repeated microbenchmark invocations."""
        n_int = len(batch.interior_level_ends)
        ends_c = (ctypes.c_uint32 * max(1, n_int))(*batch.interior_level_ends) if n_int else None
        tags_c = (ctypes.c_uint64 * batch.total_nodes)(*batch.tags)
        op_a_c = (ctypes.c_uint64 * batch.total_nodes)(*batch.op_a)
        op_b_c = (ctypes.c_uint64 * batch.total_nodes)(*batch.op_b)
        n_roots = len(batch.root_slots)
        roots_c = (ctypes.c_uint32 * max(1, n_roots))(*batch.root_slots) if n_roots else None
        scratch_c = (ctypes.c_uint64 * batch.total_nodes)()
        out_c = (ctypes.c_uint64 * max(1, n_roots))()
        return {
            "total_nodes": batch.total_nodes,
            "level0_end": batch.level0_end,
            "num_interior_levels": n_int,
            "interior_level_ends": ends_c,
            "tags": tags_c,
            "op_a": op_a_c,
            "op_b": op_b_c,
            "num_roots": n_roots,
            "root_slots": roots_c,
            "scratch": scratch_c,
            "out": out_c,
        }

    def run_prepared_hash_batch(
        self, bufs: dict[str, Any], *, backend: str = "avx512"
    ) -> ctypes.Array[Any]:
        """Invoke native batch hash directly on pre-allocated ctypes buffers."""
        if self._lib is None:
            raise ProofIndexCertError("Native DLL is not loaded")
        fn = (
            self._lib.pic_canonical_hash_batch_avx512
            if backend == "avx512"
            else self._lib.pic_canonical_hash_batch_scalar
        )
        rc = fn(
            bufs["total_nodes"],
            bufs["level0_end"],
            bufs["num_interior_levels"],
            bufs["interior_level_ends"],
            bufs["tags"],
            bufs["op_a"],
            bufs["op_b"],
            bufs["num_roots"],
            bufs["root_slots"],
            bufs["scratch"],
            bufs["out"],
        )
        if rc != 0:
            raise ProofIndexCertError(f"pic_canonical_hash_batch_{backend} failed with rc={rc}")
        out_arr: ctypes.Array[Any] = bufs["out"]
        return out_arr

    def hash_expr_batch(self, exprs: Sequence[ThmExpr], *, backend: str = "avx512") -> list[int]:
        """Compute structural hashes for ``exprs`` via AVX-512, scalar C++, or Python fallback."""
        if not exprs:
            return []
        if self._lib is None or backend == "python":
            return [hash_expr(e) for e in exprs]
        batch = pack_exprs_level_ordered(exprs)
        bufs = self.prepare_batch_buffers(batch)
        out_arr = self.run_prepared_hash_batch(bufs, backend=backend)
        return [int(out_arr[i]) for i in range(len(exprs))]

    def dedup_hashes(
        self,
        hashes: Sequence[int] | ctypes.Array[Any],
        *,
        count: int | None = None,
        backend: str = "avx512",
        return_cluster_ids: bool = True,
    ) -> DedupBucketResult:
        """Bucket uint64 theorem hashes deterministically and compute bucket digest."""
        n = len(hashes) if count is None else count
        if n == 0:
            return DedupBucketResult(
                total_count=0,
                unique_count=0,
                duplicate_clusters=0,
                duplicate_theorems=0,
                max_cluster_size=0,
                hash_probes=0,
                bucket_digest=mix2(0x301, 0, 0),
                cluster_ids=[] if return_cluster_ids else None,
            )
        if self._lib is None or backend == "python":
            seen: dict[int, list[int]] = {}
            cluster_ids: list[int] = []
            for idx in range(n):
                h = int(hashes[idx]) & MASK64
                entry = seen.get(h)
                if entry is None:
                    cid = len(seen)
                    seen[h] = [cid, 1]
                    cluster_ids.append(cid)
                else:
                    entry[1] += 1
                    cluster_ids.append(entry[0])
            dup_clusters = 0
            max_cluster = 0
            sum_acc = 0
            xor_acc = 0
            for k, (_cid, cnt) in seen.items():
                if cnt >= 2:
                    dup_clusters += 1
                if cnt > max_cluster:
                    max_cluster = cnt
                ent = mix2(0x300, k, cnt)
                sum_acc = (sum_acc + ent) & MASK64
                xor_acc ^= ent
            return DedupBucketResult(
                total_count=n,
                unique_count=len(seen),
                duplicate_clusters=dup_clusters,
                duplicate_theorems=n - len(seen),
                max_cluster_size=max_cluster,
                hash_probes=n,
                bucket_digest=mix2(0x301, sum_acc, xor_acc),
                cluster_ids=cluster_ids if return_cluster_ids else None,
            )

        if isinstance(hashes, ctypes.Array):
            h_arr = hashes
        else:
            h_arr = (ctypes.c_uint64 * n)(*(int(x) & MASK64 for x in hashes))
        cids_c = (ctypes.c_uint32 * n)() if return_cluster_ids else None
        stats_c = _PicDedupStatsC()
        fn = (
            self._lib.pic_dedup_buckets_avx512
            if backend == "avx512"
            else self._lib.pic_dedup_buckets_scalar
        )
        rc = fn(h_arr, n, cids_c, ctypes.byref(stats_c))
        if rc != 0:
            raise ProofIndexCertError(f"pic_dedup_buckets_{backend} failed with rc={rc}")
        return DedupBucketResult(
            total_count=int(stats_c.total_count),
            unique_count=int(stats_c.unique_count),
            duplicate_clusters=int(stats_c.duplicate_clusters),
            duplicate_theorems=int(stats_c.duplicate_theorems),
            max_cluster_size=int(stats_c.max_cluster_size),
            hash_probes=int(stats_c.hash_probes),
            bucket_digest=int(stats_c.bucket_digest),
            cluster_ids=[int(cids_c[i]) for i in range(n)] if cids_c is not None else None,
        )

    def verify_repo_dag(
        self, nodes: Sequence[DeclNode], *, backend: str = "avx512"
    ) -> NativeDagResult:
        """Verify FormalWeaver repo DAG via AVX-512, scalar C++, or Python fallback."""
        n = len(nodes)
        if n == 0:
            return NativeDagResult(
                num_nodes=0,
                num_edges=0,
                is_acyclic=True,
                all_upstreams_frozen_matched=True,
                all_compiled_clean=True,
                all_semantically_aligned=True,
                unaligned_count=0,
                drift_or_unfrozen_count=0,
                missing_upstream_count=0,
                cycle_node_count=0,
                repo_merkle_digest=TAG_DAG_REPO_FOLD,
                merkle_hashes=[],
                topo_ranks=[],
                node_flags=[],
            )
        if self._lib is None or backend == "python":
            return _verify_repo_dag_python(nodes)

        node_ids_c = (ctypes.c_uint32 * n)(*(nd.id for nd in nodes))
        statuses_c = (ctypes.c_uint8 * n)(*(1 if nd.status == "frozen" else 0 for nd in nodes))
        src_c = (ctypes.c_uint64 * n)(*(nd.src_hash & MASK64 for nd in nodes))
        dst_c = (ctypes.c_uint64 * n)(*(nd.dst_hash & MASK64 for nd in nodes))
        comp_c = (ctypes.c_uint8 * n)(*(1 if nd.compiled_ok else 0 for nd in nodes))
        sorry_c = (ctypes.c_uint32 * n)(*(nd.sorry_count for nd in nodes))

        offsets: list[int] = [0]
        up_ids: list[int] = []
        up_pins: list[int] = []
        for nd in nodes:
            for p in nd.deps:
                up_ids.append(p.upstream_id)
                up_pins.append(p.pinned_hash & MASK64)
            offsets.append(len(up_ids))

        offsets_c = (ctypes.c_uint32 * (n + 1))(*offsets)
        m = len(up_ids)
        up_ids_c = (ctypes.c_uint32 * m)(*up_ids) if m else None
        up_pins_c = (ctypes.c_uint64 * m)(*up_pins) if m else None

        out_merkle = (ctypes.c_uint64 * n)()
        out_ranks = (ctypes.c_uint32 * n)()
        out_flags = (ctypes.c_uint8 * n)()
        summary_c = _PicDagSummaryC()

        fn = (
            self._lib.pic_verify_repo_dag_avx512
            if backend == "avx512"
            else self._lib.pic_verify_repo_dag_scalar
        )
        rc = fn(
            n,
            node_ids_c,
            statuses_c,
            src_c,
            dst_c,
            comp_c,
            sorry_c,
            offsets_c,
            up_ids_c,
            up_pins_c,
            out_merkle,
            out_ranks,
            out_flags,
            ctypes.byref(summary_c),
        )
        if rc != 0:
            raise ProofIndexCertError(f"pic_verify_repo_dag_{backend} failed with rc={rc}")
        return NativeDagResult(
            num_nodes=int(summary_c.num_nodes),
            num_edges=int(summary_c.num_edges),
            is_acyclic=bool(summary_c.is_acyclic),
            all_upstreams_frozen_matched=bool(summary_c.all_upstreams_frozen_matched),
            all_compiled_clean=bool(summary_c.all_compiled_clean),
            all_semantically_aligned=bool(summary_c.all_semantically_aligned),
            unaligned_count=int(summary_c.unaligned_count),
            drift_or_unfrozen_count=int(summary_c.drift_or_unfrozen_count),
            missing_upstream_count=int(summary_c.missing_upstream_count),
            cycle_node_count=int(summary_c.cycle_node_count),
            repo_merkle_digest=int(summary_c.repo_merkle_digest),
            merkle_hashes=[int(out_merkle[i]) for i in range(n)],
            topo_ranks=[int(out_ranks[i]) for i in range(n)],
            node_flags=[int(out_flags[i]) for i in range(n)],
        )


def _verify_repo_dag_python(nodes: Sequence[DeclNode]) -> NativeDagResult:
    """Pure-Python bit-exact mirror of ``pic_verify_repo_dag_scalar``."""
    n = len(nodes)
    id_to_idx: dict[int, int] = {}
    for i, nd in enumerate(nodes):
        if nd.id in id_to_idx:
            raise ProofIndexCertError(f"Duplicate DeclNode id={nd.id}")
        id_to_idx[nd.id] = i

    merkle_hashes = [merkle_node_hash(nd) for nd in nodes]
    in_degree = [0] * n
    out_adj: list[list[int]] = [[] for _ in range(n)]
    resolved_deps: list[list[int]] = [[] for _ in range(n)]
    node_flags = [0] * n

    all_compiled = True
    all_aligned = True
    all_frozen = True
    unaligned_count = 0
    drift_count = 0
    missing_count = 0
    num_edges = 0

    for i, nd in enumerate(nodes):
        upstreams_ok = True
        for pin in nd.deps:
            num_edges += 1
            u_idx = id_to_idx.get(pin.upstream_id)
            if u_idx is None:
                upstreams_ok = False
                missing_count += 1
            else:
                out_adj[u_idx].append(i)
                resolved_deps[i].append(u_idx)
                in_degree[i] += 1
                u_node = nodes[u_idx]
                if u_node.status != "frozen" or u_node.dst_hash != pin.pinned_hash:
                    upstreams_ok = False
                    drift_count += 1

        comp_clean = nd.compiled_ok and nd.sorry_count == 0
        aligned = comp_clean and (nd.dst_hash == nd.src_hash)
        flags = 0
        if comp_clean:
            flags |= PIC_FLAG_COMPILED_CLEAN
        if aligned:
            flags |= PIC_FLAG_SPEC_ALIGNED
        if upstreams_ok:
            flags |= PIC_FLAG_UPSTREAMS_FROZEN
        node_flags[i] = flags

        if not comp_clean:
            all_compiled = False
        if not aligned:
            all_aligned = False
            unaligned_count += 1
        if not upstreams_ok:
            all_frozen = False

    queue = [i for i in range(n) if in_degree[i] == 0]
    topo_ranks = [0xFFFFFFFF] * n
    topo_order: list[int] = []
    head = 0
    while head < len(queue):
        u = queue[head]
        head += 1
        topo_ranks[u] = len(topo_order)
        topo_order.append(u)
        for v in out_adj[u]:
            in_degree[v] -= 1
            if in_degree[v] == 0:
                queue.append(v)

    is_acyclic = len(topo_order) == n
    if is_acyclic:
        cascade_ok = [False] * n
        for idx in topo_order:
            ok = bool(node_flags[idx] & PIC_FLAG_UPSTREAMS_FROZEN) and bool(
                node_flags[idx] & PIC_FLAG_SPEC_ALIGNED
            )
            if ok:
                for u in resolved_deps[idx]:
                    if not cascade_ok[u] or nodes[u].status != "frozen":
                        ok = False
                        break
            if ok:
                cascade_ok[idx] = True
                node_flags[idx] |= PIC_FLAG_CASCADE_CLEAN

    order_by_id = sorted(range(n), key=lambda idx: nodes[idx].id)
    repo_digest = TAG_DAG_REPO_FOLD
    for idx in order_by_id:
        repo_digest = mix2(TAG_DAG_REPO_FOLD, repo_digest, merkle_hashes[idx])

    return NativeDagResult(
        num_nodes=n,
        num_edges=num_edges,
        is_acyclic=is_acyclic,
        all_upstreams_frozen_matched=all_frozen,
        all_compiled_clean=all_compiled,
        all_semantically_aligned=all_aligned,
        unaligned_count=unaligned_count,
        drift_or_unfrozen_count=drift_count,
        missing_upstream_count=missing_count,
        cycle_node_count=n - len(topo_order),
        repo_merkle_digest=repo_digest,
        merkle_hashes=merkle_hashes,
        topo_ranks=topo_ranks,
        node_flags=node_flags,
    )
