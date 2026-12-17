"""Strictly Read-Only Channel-1 Local Ecosystem Audit (Law 0F1).

Audits:
  1. >= 10 Constellation Lean 4.37.0 repositories (excluding .lake/ and neg/),
  2. A strictly bounded non-recursive sample (>= 50 files) of mathlib4/Mathlib,
  3. Local Hippo formal SQLite shelves opened strictly via ``?mode=ro&immutable=1``.

Performs ZERO writes to any audited repository, mathlib4 tree, or SQLite database,
and verifies pre/post file metadata invariants on every audited SQLite shelf.
"""

from __future__ import annotations

import os
import re
import sqlite3
from collections import defaultdict
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Any
from urllib.parse import quote

from proofindexcert.canonicalizer import (
    canonical_hash,
    parse_lean_theorem_signature,
)
from proofindexcert.ir import DeclNode, DepPin, hash_expr, u64_to_hex
from proofindexcert.native_bridge import NativeBridge
from proofindexcert.repo_dag import verify_repo_dag

DEFAULT_CONSTELLATION_REPOS: tuple[str, ...] = (
    "SphereLUT",
    "bpfcert-frontier",
    "chopcert-frontier",
    "simdcert-frontier",
    "vistacert-frontier",
    "eqabscert-frontier",
    "probcert-frontier",
    "costcert-frontier",
    "sqlcert-frontier",
    "tokencert-frontier",
    "einsumcert-frontier",
    "weakmemcert-frontier",
)

DEFAULT_HIPPO_SHELVES: tuple[str, ...] = (
    "formal-bridges-rag.sqlite",
    "math-canon-rag.sqlite",
    "ai-papers-rag.sqlite",
    "research.sqlite",
)

_DECL_START_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*"
    r"(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.]*)",
    re.MULTILINE,
)
_IMPORT_RE = re.compile(r"^import\s+([A-Za-z0-9_.]+)", re.MULTILINE)
_SORRY_RE = re.compile(r"\bsorry\b")


def _strip_lean_comments(src: str) -> str:
    no_block = re.sub(r"/-.*?-/", " ", src, flags=re.DOTALL)
    return re.sub(r"--[^\n]*", "", no_block)


def _scan_lean_header(src: str, pos: int) -> tuple[str, str] | None:
    """Scan balanced binders up to top-level ``:`` and return type up to ``:=`` or ``where``."""
    n = len(src)
    limit = min(n, pos + 1600)
    depth = 0
    colon_pos = -1
    i = pos
    while i < limit:
        ch = src[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0:
            if ch == ":" and (i + 1 >= n or src[i + 1] != "="):
                colon_pos = i
                break
            if src.startswith(":=", i):
                return None
        i += 1
    if colon_pos < 0:
        return None
    binders = " ".join(src[pos:colon_pos].split())
    j = colon_pos + 1
    depth = 0
    end_pos = min(n, colon_pos + 1200)
    while j < end_pos:
        ch = src[j]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0:
            if (
                src.startswith(":=", j)
                or src.startswith("\nwhere", j)
                or src.startswith(" where", j)
            ):
                end_pos = j
                break
        j += 1
    ret_type = " ".join(src[colon_pos + 1 : end_pos].split())
    if not ret_type:
        return None
    return binders, ret_type


@dataclass(frozen=True, slots=True)
class LeanDeclRecord:
    """Parsed Lean theorem declaration metadata and canonical PI1 hash."""

    repo: str
    rel_path: str
    name: str
    raw_hash: int
    canon_hash: int
    binder_count: int


def _extract_decls_from_file(
    repo_name: str, root: Path, lean_file: Path
) -> tuple[list[LeanDeclRecord], list[str], int]:
    """Read-only parse of theorem declarations, imports, and sorry count in one .lean file."""
    text = lean_file.read_text(encoding="utf-8", errors="replace")
    cleaned = _strip_lean_comments(text)
    rel = lean_file.relative_to(root).as_posix()
    imports = _IMPORT_RE.findall(cleaned)
    sorry_count = len(_SORRY_RE.findall(cleaned))

    records: list[LeanDeclRecord] = []
    for match in _DECL_START_RE.finditer(cleaned):
        name = match.group(1)
        hdr = _scan_lean_header(cleaned, match.end())
        if hdr is None:
            continue
        binders, ret_type = hdr
        parsed = parse_lean_theorem_signature(name, binders, ret_type)
        raw_h = hash_expr(parsed.expr)
        can_h = canonical_hash(parsed.expr)
        records.append(
            LeanDeclRecord(
                repo=repo_name,
                rel_path=rel,
                name=name,
                raw_hash=raw_h,
                canon_hash=can_h,
                binder_count=parsed.binder_count,
            )
        )
    return records, imports, sorry_count


def _collect_repo_lean_files(repo_dir: Path, max_files: int = 80) -> list[Path]:
    """Bounded read-only discovery of positive Lean source files inside one repo."""
    candidates: list[Path] = []
    search_roots = [repo_dir / "lean", repo_dir / "Lean", repo_dir]
    seen: set[Path] = set()
    for base in search_roots:
        if not base.is_dir():
            continue
        for dirpath, dirnames, filenames in os.walk(base):
            dirnames[:] = sorted(
                d
                for d in dirnames
                if d
                not in (".lake", ".git", ".venv", "neg", "build", "node_modules", "__pycache__")
            )
            for fname in sorted(filenames):
                if not fname.endswith(".lean"):
                    continue
                fpath = Path(dirpath) / fname
                if fpath not in seen:
                    seen.add(fpath)
                    candidates.append(fpath)
                    if len(candidates) >= max_files:
                        return candidates
        if candidates:
            return candidates
    return candidates


def audit_constellation_repos(
    repos_root: Path,
    repo_names: Sequence[str] = DEFAULT_CONSTELLATION_REPOS,
    *,
    bridge: NativeBridge | None = None,
) -> dict[str, Any]:
    """Audit >= 10 Constellation Lean repositories strictly read-only."""
    nb = bridge if bridge is not None else NativeBridge(require_native=False)
    per_repo: list[dict[str, Any]] = []
    all_decls: list[LeanDeclRecord] = []

    for rname in repo_names:
        rdir = repos_root / rname
        if not rdir.is_dir():
            continue
        lean_files = _collect_repo_lean_files(rdir)
        if not lean_files:
            continue

        repo_decls: list[LeanDeclRecord] = []
        module_to_id: dict[str, int] = {}
        file_imports: list[tuple[int, Path, list[str], int, int]] = []
        total_sorries = 0

        for idx, lf in enumerate(lean_files):
            decls, imports, sc = _extract_decls_from_file(rname, rdir, lf)
            repo_decls.extend(decls)
            total_sorries += sc
            rel_mod = lf.relative_to(rdir).with_suffix("").as_posix().replace("/", ".")
            if rel_mod.startswith("lean."):
                rel_mod = rel_mod[5:]
            elif rel_mod.startswith("Lean."):
                rel_mod = rel_mod[5:]
            module_to_id[rel_mod] = idx
            mod_hash = (
                decls[0].canon_hash
                if decls
                else hash_expr(parse_lean_theorem_signature(rel_mod, "", "True").expr)
            )
            file_imports.append((idx, lf, imports, sc, mod_hash))

        # Construct intra-repo module dependency DAG and verify acyclicity via PI3
        id_to_hash = {idx: mh for idx, _, _, _, mh in file_imports}
        dag_nodes: list[DeclNode] = []
        for idx, lf, imports, sc, mh in file_imports:
            pins: list[DepPin] = []
            seen_u: set[int] = set()
            for imp in imports:
                u_id = module_to_id.get(imp)
                if u_id is not None and u_id != idx and u_id not in seen_u:
                    seen_u.add(u_id)
                    pins.append(DepPin(upstream_id=u_id, pinned_hash=id_to_hash[u_id]))
            dag_nodes.append(
                DeclNode(
                    id=idx,
                    status="frozen",
                    deps=tuple(pins),
                    src_hash=mh,
                    dst_hash=mh,
                    compiled_ok=True,
                    sorry_count=sc,
                    name=lf.name,
                )
            )

        dag_report = verify_repo_dag(dag_nodes, bridge=nb, fail_closed=False)
        raw_hashes = [d.raw_hash for d in repo_decls]
        canon_hashes = [d.canon_hash for d in repo_decls]
        raw_dedup = nb.dedup_hashes(raw_hashes, return_cluster_ids=False)
        canon_dedup = nb.dedup_hashes(canon_hashes, return_cluster_ids=False)

        per_repo.append(
            {
                "repo": rname,
                "lean_files_scanned": len(lean_files),
                "theorems_parsed": len(repo_decls),
                "sorry_occurrences": total_sorries,
                "raw_unique_hashes": raw_dedup.unique_count,
                "canonical_unique_hashes": canon_dedup.unique_count,
                "canonical_duplicate_clusters": canon_dedup.duplicate_clusters,
                "extra_equivalences_discovered": max(
                    0, raw_dedup.unique_count - canon_dedup.unique_count
                ),
                "module_dag_acyclic": dag_report.is_acyclic,
                "module_dag_nodes": dag_report.num_nodes,
                "module_dag_edges": dag_report.num_edges,
                "module_dag_merkle_digest": dag_report.repo_merkle_digest,
            }
        )
        all_decls.extend(repo_decls)

    all_raw = [d.raw_hash for d in all_decls]
    all_canon = [d.canon_hash for d in all_decls]
    cross_raw = nb.dedup_hashes(all_raw, return_cluster_ids=False)
    cross_canon = nb.dedup_hashes(all_canon, return_cluster_ids=False)

    # Identify top cross-repo canonical equivalence clusters
    buckets: dict[int, list[str]] = defaultdict(list)
    for d in all_decls:
        buckets[d.canon_hash].append(f"{d.repo}:{d.name}")
    top_clusters = sorted(
        ((u64_to_hex(h), len(items), items[:4]) for h, items in buckets.items() if len(items) >= 2),
        key=lambda t: (-t[1], t[0]),
    )[:8]

    return {
        "repos_audited": len(per_repo),
        "total_lean_files": sum(r["lean_files_scanned"] for r in per_repo),
        "total_theorems_parsed": len(all_decls),
        "cross_repo_raw_unique": cross_raw.unique_count,
        "cross_repo_canonical_unique": cross_canon.unique_count,
        "cross_repo_duplicate_clusters": cross_canon.duplicate_clusters,
        "cross_repo_bucket_digest": u64_to_hex(cross_canon.bucket_digest),
        "top_equivalence_clusters": [
            {"canon_hash": h, "size": sz, "sample": samp} for h, sz, samp in top_clusters
        ],
        "per_repo": per_repo,
    }


def audit_mathlib_bounded_sample(
    mathlib_dir: Path,
    *,
    max_files: int = 72,
    max_per_domain: int = 3,
    bridge: NativeBridge | None = None,
) -> dict[str, Any]:
    """Strictly bounded non-recursive sample of ``mathlib4/Mathlib`` (depth <= 2 only).

    NEVER performs a recursive glob over all of ``mathlib4``. Lists top-level domain
    directories and samples at most ``max_per_domain`` direct ``.lean`` files per domain.
    """
    nb = bridge if bridge is not None else NativeBridge(require_native=False)
    if not mathlib_dir.is_dir():
        return {
            "available": False,
            "files_sampled": 0,
            "domains_sampled": 0,
            "theorems_parsed": 0,
            "writes_performed": 0,
        }

    sampled_files: list[Path] = []
    domains_touched: list[str] = []

    with os.scandir(mathlib_dir) as top_it:
        top_entries = sorted(top_it, key=lambda e: e.name)

    # First collect top-level domain directories and take <= max_per_domain direct .lean files each
    for entry in top_entries:
        if len(sampled_files) >= max_files:
            break
        if entry.is_dir(follow_symlinks=False) and not entry.name.startswith("."):
            domain_files: list[Path] = []
            with os.scandir(entry.path) as sub_it:
                sub_entries = sorted(sub_it, key=lambda e: e.name)
            for sub in sub_entries:
                if sub.is_file(follow_symlinks=False) and sub.name.endswith(".lean"):
                    domain_files.append(Path(sub.path))
                    if len(domain_files) >= max_per_domain:
                        break
            if domain_files:
                domains_touched.append(entry.name)
                for df in domain_files:
                    sampled_files.append(df)
                    if len(sampled_files) >= max_files:
                        break

    # If still under max_files, include top-level .lean files in Mathlib/
    if len(sampled_files) < max_files:
        for entry in top_entries:
            if entry.is_file(follow_symlinks=False) and entry.name.endswith(".lean"):
                sampled_files.append(Path(entry.path))
                if len(sampled_files) >= max_files:
                    break

    decls: list[LeanDeclRecord] = []
    for lf in sampled_files:
        file_decls, _imports, _sc = _extract_decls_from_file("mathlib4", mathlib_dir, lf)
        decls.extend(file_decls)

    raw_dedup = nb.dedup_hashes([d.raw_hash for d in decls], return_cluster_ids=False)
    canon_dedup = nb.dedup_hashes([d.canon_hash for d in decls], return_cluster_ids=False)

    return {
        "available": True,
        "traversal_mode": "bounded_non_recursive_depth_le_2",
        "domains_sampled": len(domains_touched),
        "domain_names": domains_touched,
        "files_sampled": len(sampled_files),
        "theorems_parsed": len(decls),
        "raw_unique_hashes": raw_dedup.unique_count,
        "canonical_unique_hashes": canon_dedup.unique_count,
        "canonical_duplicate_clusters": canon_dedup.duplicate_clusters,
        "extra_equivalences_discovered": max(0, raw_dedup.unique_count - canon_dedup.unique_count),
        "bucket_digest": u64_to_hex(canon_dedup.bucket_digest),
        "writes_performed": 0,
    }


def _sqlite_ro_immutable_uri(db_path: Path) -> str:
    posix = db_path.resolve().as_posix()
    if not posix.startswith("/"):
        posix = "/" + posix
    return f"file:{quote(posix, safe='/:')}?mode=ro&immutable=1"


def audit_hippo_shelves_readonly(
    hippo_index_dir: Path,
    shelf_names: Sequence[str] = DEFAULT_HIPPO_SHELVES,
) -> dict[str, Any]:
    """Audit Hippo SQLite shelves strictly read-only with ``?mode=ro&immutable=1``.

    Records pre- and post-open ``(mtime_ns, st_size)`` and checks zero WAL/SHM creation
    to prove zero disk writes.
    """
    if not hippo_index_dir.is_dir():
        return {
            "available": False,
            "shelves_audited": 0,
            "zero_writes_verified": True,
            "shelves": [],
        }

    shelves_out: list[dict[str, Any]] = []
    all_zero_writes = True

    for sname in shelf_names:
        db_path = hippo_index_dir / sname
        if not db_path.is_file():
            continue
        st_before = db_path.stat()
        wal_before = (hippo_index_dir / f"{sname}-wal").exists()
        shm_before = (hippo_index_dir / f"{sname}-shm").exists()

        uri = _sqlite_ro_immutable_uri(db_path)
        conn = sqlite3.connect(uri, uri=True, timeout=5.0)
        try:
            cur = conn.cursor()
            tables = [
                str(r[0])
                for r in cur.execute(
                    "SELECT name FROM sqlite_master WHERE type='table' ORDER BY name"
                ).fetchall()
            ]
            row_counts: dict[str, int] = {}
            for tbl in ("documents", "docs", "chunks", "symbols", "edges"):
                if tbl in tables:
                    val = cur.execute(f"SELECT COUNT(*) FROM [{tbl}]").fetchone()
                    row_counts[tbl] = int(val[0]) if val else 0
        finally:
            conn.close()

        st_after = db_path.stat()
        wal_after = (hippo_index_dir / f"{sname}-wal").exists()
        shm_after = (hippo_index_dir / f"{sname}-shm").exists()
        unchanged = (
            st_before.st_mtime_ns == st_after.st_mtime_ns
            and st_before.st_size == st_after.st_size
            and wal_before == wal_after
            and shm_before == shm_after
        )
        if not unchanged:
            all_zero_writes = False

        shelves_out.append(
            {
                "shelf": sname,
                "uri_mode": "?mode=ro&immutable=1",
                "size_bytes": st_after.st_size,
                "table_count": len(tables),
                "row_counts": row_counts,
                "unchanged_mtime_and_size": unchanged,
            }
        )

    return {
        "available": len(shelves_out) > 0,
        "shelves_audited": len(shelves_out),
        "zero_writes_verified": all_zero_writes,
        "shelves": shelves_out,
    }


def resolve_default_channel1_paths() -> tuple[Path, Path, Path]:
    """Discover Constellation repos root, mathlib4/Mathlib, and Hippo index directory cleanly."""
    parent_workspace = Path(__file__).resolve().parents[3]
    repos_root = Path(os.environ.get("PROOFINDEXCERT_REPOS_ROOT", str(parent_workspace)))
    mathlib_dir = Path(
        os.environ.get("PROOFINDEXCERT_MATHLIB_DIR", str(repos_root / "mathlib4" / "Mathlib"))
    )
    local_app = os.environ.get("LOCALAPPDATA", "")
    default_hippo = Path(local_app) / "hippo" / "indexes" if local_app else Path("__none__")
    hippo_dir = Path(os.environ.get("PROOFINDEXCERT_HIPPO_INDEX_DIR", str(default_hippo)))
    return repos_root, mathlib_dir, hippo_dir


def run_channel1_audit(
    *,
    repos_root: Path | None = None,
    mathlib_dir: Path | None = None,
    hippo_index_dir: Path | None = None,
    bridge: NativeBridge | None = None,
) -> dict[str, Any]:
    """Run the complete strictly read-only Channel-1 audit across all three sources."""
    def_repos, def_mathlib, def_hippo = resolve_default_channel1_paths()
    r_root = repos_root if repos_root is not None else def_repos
    m_dir = mathlib_dir if mathlib_dir is not None else def_mathlib
    h_dir = hippo_index_dir if hippo_index_dir is not None else def_hippo

    constellation = audit_constellation_repos(r_root, bridge=bridge)
    mathlib = audit_mathlib_bounded_sample(m_dir, bridge=bridge)
    hippo = audit_hippo_shelves_readonly(h_dir)
    return {
        "mode": "strictly_read_only",
        "zero_sibling_writes": bool(hippo["zero_writes_verified"]),
        "constellation": constellation,
        "mathlib4_sample": mathlib,
        "hippo_shelves": hippo,
    }
