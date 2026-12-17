#define PROOFINDEXCERT_BUILDING_DLL
#include "proofindexcert_avx512.h"

#include <algorithm>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <numeric>
#include <vector>

#if defined(_MSC_VER)
  #pragma float_control(precise, on, push)
  #pragma fp_contract(off)
  #include <immintrin.h>
  #include <intrin.h>
#elif defined(__AVX512F__)
  #include <immintrin.h>
  #if defined(__x86_64__) || defined(_M_X64)
    #include <cpuid.h>
  #endif
#endif

namespace {

inline uint32_t ctz_u32(uint32_t x) noexcept {
#if defined(_MSC_VER)
    unsigned long idx = 0;
    _BitScanForward(&idx, x);
    return static_cast<uint32_t>(idx);
#else
    return static_cast<uint32_t>(__builtin_ctz(x));
#endif
}

inline uint64_t splitmix64_impl(uint64_t x) noexcept {
    uint64_t z1 = (x ^ (x >> 30)) * PIC_SPLITMIX_M1;
    uint64_t z2 = (z1 ^ (z1 >> 27)) * PIC_SPLITMIX_M2;
    return z2 ^ (z2 >> 31);
}

inline uint64_t mix2_impl(uint64_t tag, uint64_t a, uint64_t b) noexcept {
    uint64_t h0 = splitmix64_impl(tag + PIC_MIX_C1);
    uint64_t h1 = splitmix64_impl(h0 ^ (a + PIC_MIX_C1));
    return splitmix64_impl(h1 ^ (b + PIC_MIX_C2));
}

bool cpu_supports_avx512f_impl() noexcept {
#if defined(_MSC_VER) && (defined(_M_X64) || defined(_M_IX86))
    int info[4] = {0, 0, 0, 0};
    __cpuid(info, 0);
    if (info[0] < 7) {
        return false;
    }
    int info1[4] = {0, 0, 0, 0};
    __cpuid(info1, 1);
    const bool has_osxsave = (info1[2] & (1 << 27)) != 0;
    if (!has_osxsave) {
        return false;
    }
    const unsigned long long xcr0 = _xgetbv(0);
    /* Require XMM (bit 1), YMM (bit 2), opmask (bit 5), ZMM_Hi256 (bit 6), Hi16_ZMM (bit 7) */
    if ((xcr0 & 0xE6ULL) != 0xE6ULL) {
        return false;
    }
    int info7[4] = {0, 0, 0, 0};
    __cpuidex(info7, 7, 0);
    return (info7[1] & (1 << 16)) != 0; /* EBX bit 16 = AVX-512F */
#elif defined(__AVX512F__) && (defined(__x86_64__) || defined(__i386__))
    unsigned int eax = 0, ebx = 0, ecx = 0, edx = 0;
    if (!__get_cpuid(1, &eax, &ebx, &ecx, &edx)) {
        return false;
    }
    if ((ecx & (1u << 27)) == 0) {
        return false;
    }
    unsigned int xcr0_lo = 0, xcr0_hi = 0;
    __asm__ __volatile__("xgetbv" : "=a"(xcr0_lo), "=d"(xcr0_hi) : "c"(0));
    if ((xcr0_lo & 0xE6u) != 0xE6u) {
        return false;
    }
    if (!__get_cpuid_count(7, 0, &eax, &ebx, &ecx, &edx)) {
        return false;
    }
    return (ebx & (1u << 16)) != 0;
#else
    return false;
#endif
}

bool has_avx512f_cached() noexcept {
    static const bool supported = cpu_supports_avx512f_impl();
    return supported;
}

#if defined(__AVX512F__) || (defined(_MSC_VER) && defined(__AVX512F__))
#define PIC_COMPILE_AVX512F 1
#elif defined(_MSC_VER) && (defined(_M_X64) || defined(_M_IX86))
#define PIC_COMPILE_AVX512F 1
#else
#define PIC_COMPILE_AVX512F 0
#endif

#if PIC_COMPILE_AVX512F
/* Pure AVX-512F exact 64x64->64 unsigned multiply (zero AVX-512DQ dependency). */
static inline __m512i mul64_const_avx512f(__m512i a, __m512i c_lo, __m512i c_hi) noexcept {
    const __m512i a_hi = _mm512_srli_epi64(a, 32);
    const __m512i lo_lo = _mm512_mul_epu32(a, c_lo);
    const __m512i lo_hi = _mm512_mul_epu32(a, c_hi);
    const __m512i hi_lo = _mm512_mul_epu32(a_hi, c_lo);
    const __m512i cross = _mm512_slli_epi64(_mm512_add_epi64(lo_hi, hi_lo), 32);
    return _mm512_add_epi64(lo_lo, cross);
}

static inline __m512i splitmix64_avx512f(
    __m512i x,
    __m512i m1_lo, __m512i m1_hi,
    __m512i m2_lo, __m512i m2_hi
) noexcept {
    __m512i z1 = _mm512_xor_si512(x, _mm512_srli_epi64(x, 30));
    z1 = mul64_const_avx512f(z1, m1_lo, m1_hi);
    __m512i z2 = _mm512_xor_si512(z1, _mm512_srli_epi64(z1, 27));
    z2 = mul64_const_avx512f(z2, m2_lo, m2_hi);
    return _mm512_xor_si512(z2, _mm512_srli_epi64(z2, 31));
}

static inline __m512i mix2_avx512f(
    __m512i vtag, __m512i va, __m512i vb,
    __m512i vc1, __m512i vc2,
    __m512i m1_lo, __m512i m1_hi,
    __m512i m2_lo, __m512i m2_hi
) noexcept {
    const __m512i h0 = splitmix64_avx512f(_mm512_add_epi64(vtag, vc1), m1_lo, m1_hi, m2_lo, m2_hi);
    const __m512i h1 = splitmix64_avx512f(_mm512_xor_si512(h0, _mm512_add_epi64(va, vc1)),
                                          m1_lo, m1_hi, m2_lo, m2_hi);
    return splitmix64_avx512f(_mm512_xor_si512(h1, _mm512_add_epi64(vb, vc2)),
                              m1_lo, m1_hi, m2_lo, m2_hi);
}
#endif /* PIC_COMPILE_AVX512F */

int32_t validate_hash_batch_header(
    uint32_t total_nodes,
    uint32_t level0_end,
    uint32_t num_interior_levels,
    const uint32_t* interior_level_ends,
    const uint64_t* tags,
    const uint64_t* op_a,
    const uint64_t* op_b,
    uint32_t num_roots,
    const uint32_t* root_slots,
    const uint64_t* out_root_hashes
) noexcept {
    if (total_nodes < 2U || level0_end < 2U || level0_end > total_nodes) {
        return -1;
    }
    if (!tags || !op_a || !op_b) {
        return -1;
    }
    if (num_roots > 0U && (!root_slots || !out_root_hashes)) {
        return -1;
    }
    if (num_interior_levels > 0U && !interior_level_ends) {
        return -2;
    }
    uint32_t prev = level0_end;
    for (uint32_t lvl = 0U; lvl < num_interior_levels; ++lvl) {
        const uint32_t end = interior_level_ends[lvl];
        if (end < prev || end > total_nodes) {
            return -2;
        }
        prev = end;
    }
    if (prev != total_nodes) {
        return -2;
    }
    return 0;
}

/* Aligned 64-byte buffer helper for AVX-512 open-addressed dedup table */
struct AlignedU64Deleter {
    void operator()(uint64_t* p) const noexcept {
#if defined(_MSC_VER)
        _aligned_free(p);
#else
        std::free(p);
#endif
    }
};

std::unique_ptr<uint64_t[], AlignedU64Deleter> alloc_aligned_u64(size_t count) {
    const size_t bytes = ((count * sizeof(uint64_t)) + 63U) & ~size_t(63U);
#if defined(_MSC_VER)
    auto* ptr = static_cast<uint64_t*>(_aligned_malloc(bytes, 64U));
#else
    void* raw = nullptr;
    if (posix_memalign(&raw, 64U, bytes) != 0) {
        raw = nullptr;
    }
    auto* ptr = static_cast<uint64_t*>(raw);
#endif
    if (ptr) {
        std::memset(ptr, 0, bytes);
    }
    return std::unique_ptr<uint64_t[], AlignedU64Deleter>(ptr);
}

/* Core RepoDAG verifier parameterized by SIMD flag */
int32_t verify_repo_dag_impl(
    bool use_avx512,
    uint32_t num_nodes,
    const uint32_t* node_ids,
    const uint8_t* statuses,
    const uint64_t* src_hashes,
    const uint64_t* dst_hashes,
    const uint8_t* compiled_ok,
    const uint32_t* sorry_counts,
    const uint32_t* dep_offsets,
    const uint32_t* dep_upstream_ids,
    const uint64_t* dep_pinned_hashes,
    uint64_t* out_merkle_hashes,
    uint32_t* out_topo_ranks,
    uint8_t* out_node_flags,
    PicDagSummary* out_summary
) {
    if (!out_summary || !dep_offsets) {
        return -1;
    }
    std::memset(out_summary, 0, sizeof(PicDagSummary));
    out_summary->num_nodes = num_nodes;
    if (num_nodes == 0U) {
        out_summary->is_acyclic = 1U;
        out_summary->all_upstreams_frozen_matched = 1U;
        out_summary->all_compiled_clean = 1U;
        out_summary->all_semantically_aligned = 1U;
        out_summary->repo_merkle_digest = PIC_DAG_REPO_FOLD;
        return 0;
    }
    if (!node_ids || !statuses || !src_hashes || !dst_hashes || !compiled_ok || !sorry_counts ||
        !out_merkle_hashes || !out_topo_ranks || !out_node_flags) {
        return -1;
    }
    if (dep_offsets[0] != 0U) {
        return -2;
    }
    for (uint32_t i = 0U; i < num_nodes; ++i) {
        if (dep_offsets[i + 1U] < dep_offsets[i]) {
            return -2;
        }
    }
    const uint32_t num_edges = dep_offsets[num_nodes];
    if (num_edges > 0U && (!dep_upstream_ids || !dep_pinned_hashes)) {
        return -1;
    }
    out_summary->num_edges = num_edges;

    /* Build open-addressed map: node_id -> index in [0, num_nodes). Reject duplicate IDs. */
    size_t cap = 16U;
    while (cap < static_cast<size_t>(num_nodes) * 2U) {
        cap <<= 1U;
    }
    const size_t mask = cap - 1U;
    std::vector<uint32_t> id_keys(cap, 0U);
    std::vector<uint32_t> id_vals(cap, 0U);
    std::vector<uint8_t> id_occ(cap, 0U);

    for (uint32_t i = 0U; i < num_nodes; ++i) {
        const uint32_t nid = node_ids[i];
        size_t pos = static_cast<size_t>(splitmix64_impl(static_cast<uint64_t>(nid))) & mask;
        while (id_occ[pos]) {
            if (id_keys[pos] == nid) {
                return -3; /* duplicate node_id */
            }
            pos = (pos + 1U) & mask;
        }
        id_occ[pos] = 1U;
        id_keys[pos] = nid;
        id_vals[pos] = i;
    }

    auto find_node_idx = [&](uint32_t nid, uint32_t& idx_out) -> bool {
        size_t pos = static_cast<size_t>(splitmix64_impl(static_cast<uint64_t>(nid))) & mask;
        while (id_occ[pos]) {
            if (id_keys[pos] == nid) {
                idx_out = id_vals[pos];
                return true;
            }
            pos = (pos + 1U) & mask;
        }
        return false;
    };

    const bool simd_active = use_avx512 && has_avx512f_cached();
    /* Step 1: Compute node base hashes and edge pin hashes (AVX-512 8-wide or scalar) */
    std::vector<uint64_t> base_hashes(num_nodes);
    std::vector<uint64_t> edge_pin_hashes(num_edges);

#if PIC_COMPILE_AVX512F
    if (simd_active) {
        const __m512i vc1 = _mm512_set1_epi64(static_cast<long long>(PIC_MIX_C1));
        const __m512i vc2 = _mm512_set1_epi64(static_cast<long long>(PIC_MIX_C2));
        const __m512i m1_lo = _mm512_set1_epi64(static_cast<long long>(PIC_SPLITMIX_M1));
        const __m512i m1_hi = _mm512_srli_epi64(m1_lo, 32);
        const __m512i m2_lo = _mm512_set1_epi64(static_cast<long long>(PIC_SPLITMIX_M2));
        const __m512i m2_hi = _mm512_srli_epi64(m2_lo, 32);
        const __m512i vtag_base = _mm512_set1_epi64(static_cast<long long>(PIC_DAG_NODE_BASE));
        const __m512i vtag_pair = _mm512_set1_epi64(static_cast<long long>(PIC_DAG_HASH_PAIR));
        const __m512i vtag_pin  = _mm512_set1_epi64(static_cast<long long>(PIC_DAG_DEP_PIN));

        uint32_t i = 0U;
        for (; i + 8U <= num_nodes; i += 8U) {
            const __m256i vid32 = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(node_ids + i));
            const __m512i vid = _mm512_cvtepu32_epi64(vid32);
            const __m512i vsrc = _mm512_loadu_si512(reinterpret_cast<const void*>(src_hashes + i));
            const __m512i vdst = _mm512_loadu_si512(reinterpret_cast<const void*>(dst_hashes + i));
            const __m512i vpair = mix2_avx512f(vtag_pair, vsrc, vdst, vc1, vc2, m1_lo, m1_hi, m2_lo, m2_hi);
            const __m512i vbase = mix2_avx512f(vtag_base, vid, vpair, vc1, vc2, m1_lo, m1_hi, m2_lo, m2_hi);
            _mm512_storeu_si512(reinterpret_cast<void*>(base_hashes.data() + i), vbase);
        }
        for (; i < num_nodes; ++i) {
            base_hashes[i] = mix2_impl(PIC_DAG_NODE_BASE, static_cast<uint64_t>(node_ids[i]),
                                       mix2_impl(PIC_DAG_HASH_PAIR, src_hashes[i], dst_hashes[i]));
        }

        uint32_t e = 0U;
        for (; e + 8U <= num_edges; e += 8U) {
            const __m256i vu32 = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(dep_upstream_ids + e));
            const __m512i vu = _mm512_cvtepu32_epi64(vu32);
            const __m512i vpin = _mm512_loadu_si512(reinterpret_cast<const void*>(dep_pinned_hashes + e));
            const __m512i vph = mix2_avx512f(vtag_pin, vu, vpin, vc1, vc2, m1_lo, m1_hi, m2_lo, m2_hi);
            _mm512_storeu_si512(reinterpret_cast<void*>(edge_pin_hashes.data() + e), vph);
        }
        for (; e < num_edges; ++e) {
            edge_pin_hashes[e] = mix2_impl(PIC_DAG_DEP_PIN, static_cast<uint64_t>(dep_upstream_ids[e]),
                                           dep_pinned_hashes[e]);
        }
    } else
#endif
    {
        (void)simd_active;
#if defined(_MSC_VER)
#pragma loop(no_vector)
#endif
        for (uint32_t i = 0U; i < num_nodes; ++i) {
            base_hashes[i] = mix2_impl(PIC_DAG_NODE_BASE, static_cast<uint64_t>(node_ids[i]),
                                       mix2_impl(PIC_DAG_HASH_PAIR, src_hashes[i], dst_hashes[i]));
        }
#if defined(_MSC_VER)
#pragma loop(no_vector)
#endif
        for (uint32_t e = 0U; e < num_edges; ++e) {
            edge_pin_hashes[e] = mix2_impl(PIC_DAG_DEP_PIN, static_cast<uint64_t>(dep_upstream_ids[e]),
                                           dep_pinned_hashes[e]);
        }
    }

    /* Step 2: Fold per-node Merkle hash, check direct upstream frozen+pinned, build Kahn graph */
    std::vector<uint32_t> in_degree(num_nodes, 0U);
    std::vector<std::vector<uint32_t>> out_adj(num_nodes);
    std::vector<std::vector<uint32_t>> resolved_deps(num_nodes);

    uint8_t all_compiled = 1U;
    uint8_t all_aligned = 1U;
    uint8_t all_frozen = 1U;
    uint32_t unaligned_count = 0U;
    uint32_t drift_count = 0U;
    uint32_t missing_count = 0U;

    for (uint32_t i = 0U; i < num_nodes; ++i) {
        uint64_t acc = base_hashes[i];
        const uint32_t beg = dep_offsets[i];
        const uint32_t end = dep_offsets[i + 1U];
        uint8_t upstreams_ok = 1U;

        resolved_deps[i].reserve(end - beg);
        for (uint32_t e = beg; e < end; ++e) {
            acc = mix2_impl(PIC_DAG_DEP_FOLD, acc, edge_pin_hashes[e]);
            uint32_t u_idx = 0U;
            if (!find_node_idx(dep_upstream_ids[e], u_idx)) {
                upstreams_ok = 0U;
                ++missing_count;
            } else {
                out_adj[u_idx].push_back(i);
                resolved_deps[i].push_back(u_idx);
                ++in_degree[i];
                if (statuses[u_idx] != PIC_STATUS_FROZEN || dst_hashes[u_idx] != dep_pinned_hashes[e]) {
                    upstreams_ok = 0U;
                    ++drift_count;
                }
            }
        }
        out_merkle_hashes[i] = acc;

        const uint8_t comp_clean = (compiled_ok[i] != 0U && sorry_counts[i] == 0U) ? 1U : 0U;
        const uint8_t aligned = (comp_clean != 0U && dst_hashes[i] == src_hashes[i]) ? 1U : 0U;

        uint8_t flags = 0U;
        if (comp_clean) flags |= PIC_FLAG_COMPILED_CLEAN;
        if (aligned) flags |= PIC_FLAG_SPEC_ALIGNED;
        if (upstreams_ok) flags |= PIC_FLAG_UPSTREAMS_FROZEN;
        out_node_flags[i] = flags;

        if (!comp_clean) all_compiled = 0U;
        if (!aligned) {
            all_aligned = 0U;
            ++unaligned_count;
        }
        if (!upstreams_ok) all_frozen = 0U;
    }

    /* Step 3: Kahn's strict topological rank ordering (exact acyclicity proof) */
    std::vector<uint32_t> queue;
    queue.reserve(num_nodes);
    for (uint32_t i = 0U; i < num_nodes; ++i) {
        out_topo_ranks[i] = UINT32_MAX;
        if (in_degree[i] == 0U) {
            queue.push_back(i);
        }
    }

    std::vector<uint32_t> topo_order;
    topo_order.reserve(num_nodes);
    size_t q_head = 0U;
    while (q_head < queue.size()) {
        const uint32_t u = queue[q_head++];
        out_topo_ranks[u] = static_cast<uint32_t>(topo_order.size());
        topo_order.push_back(u);
        for (uint32_t v : out_adj[u]) {
            if (--in_degree[v] == 0U) {
                queue.push_back(v);
            }
        }
    }

    const uint8_t is_acyclic = (topo_order.size() == static_cast<size_t>(num_nodes)) ? 1U : 0U;
    out_summary->is_acyclic = is_acyclic;
    out_summary->cycle_node_count = num_nodes - static_cast<uint32_t>(topo_order.size());

    /* Step 4: Transitive frozen-upstream & alignment cascade verification */
    if (is_acyclic) {
        /* For moderate DAGs (<= 4096 nodes), verify transitive ancestor bitsets via 512-bit AVX-512 OR */
        if (num_nodes <= 4096U) {
            const uint32_t words_per_row = ((num_nodes + 511U) / 512U) * 8U;
            auto anc_bits = alloc_aligned_u64(static_cast<size_t>(num_nodes) * words_per_row);
            auto bad_mask = alloc_aligned_u64(words_per_row);
            for (uint32_t i = 0U; i < num_nodes; ++i) {
                const bool node_good_as_upstream =
                    (statuses[i] == PIC_STATUS_FROZEN) &&
                    ((out_node_flags[i] & PIC_FLAG_SPEC_ALIGNED) != 0U) &&
                    ((out_node_flags[i] & PIC_FLAG_UPSTREAMS_FROZEN) != 0U);
                if (!node_good_as_upstream) {
                    bad_mask[i >> 6] |= (1ULL << (i & 63U));
                }
            }
            for (uint32_t idx : topo_order) {
                uint64_t* dst_row = anc_bits.get() + static_cast<size_t>(idx) * words_per_row;
                for (uint32_t u : resolved_deps[idx]) {
                    dst_row[u >> 6] |= (1ULL << (u & 63U));
                    const uint64_t* src_row = anc_bits.get() + static_cast<size_t>(u) * words_per_row;
#if PIC_COMPILE_AVX512F
                    if (simd_active) {
                        for (uint32_t w = 0U; w < words_per_row; w += 8U) {
                            const __m512i va = _mm512_load_si512(reinterpret_cast<const void*>(dst_row + w));
                            const __m512i vb = _mm512_load_si512(reinterpret_cast<const void*>(src_row + w));
                            _mm512_store_si512(reinterpret_cast<void*>(dst_row + w), _mm512_or_si512(va, vb));
                        }
                    } else
#endif
                    {
#if defined(_MSC_VER)
#pragma loop(no_vector)
#endif
                        for (uint32_t w = 0U; w < words_per_row; ++w) {
                            dst_row[w] |= src_row[w];
                        }
                    }
                }
                uint64_t bad_hit = 0ULL;
                for (uint32_t w = 0U; w < words_per_row; ++w) {
                    bad_hit |= (dst_row[w] & bad_mask[w]);
                }
                if (bad_hit == 0ULL && (out_node_flags[idx] & PIC_FLAG_UPSTREAMS_FROZEN) != 0U &&
                    (out_node_flags[idx] & PIC_FLAG_SPEC_ALIGNED) != 0U) {
                    out_node_flags[idx] |= PIC_FLAG_CASCADE_CLEAN;
                }
            }
        } else {
            /* Linear O(V+E) topological propagation for massive DAGs */
            std::vector<uint8_t> cascade_ok(num_nodes, 0U);
            for (uint32_t idx : topo_order) {
                bool ok = ((out_node_flags[idx] & PIC_FLAG_UPSTREAMS_FROZEN) != 0U) &&
                          ((out_node_flags[idx] & PIC_FLAG_SPEC_ALIGNED) != 0U);
                if (ok) {
                    for (uint32_t u : resolved_deps[idx]) {
                        if (!cascade_ok[u] || statuses[u] != PIC_STATUS_FROZEN) {
                            ok = false;
                            break;
                        }
                    }
                }
                if (ok) {
                    cascade_ok[idx] = 1U;
                    out_node_flags[idx] |= PIC_FLAG_CASCADE_CLEAN;
                }
            }
        }
    }

    /* Step 5: Deterministic repo Merkle digest ordered by ascending node_id */
    std::vector<uint32_t> order_by_id(num_nodes);
    std::iota(order_by_id.begin(), order_by_id.end(), 0U);
    std::sort(order_by_id.begin(), order_by_id.end(), [&](uint32_t a, uint32_t b) {
        return node_ids[a] < node_ids[b];
    });
    uint64_t repo_digest = PIC_DAG_REPO_FOLD;
    for (uint32_t idx : order_by_id) {
        repo_digest = mix2_impl(PIC_DAG_REPO_FOLD, repo_digest, out_merkle_hashes[idx]);
    }

    out_summary->all_upstreams_frozen_matched = all_frozen;
    out_summary->all_compiled_clean = all_compiled;
    out_summary->all_semantically_aligned = all_aligned;
    out_summary->unaligned_count = unaligned_count;
    out_summary->drift_or_unfrozen_count = drift_count;
    out_summary->missing_upstream_count = missing_count;
    out_summary->repo_merkle_digest = repo_digest;
    return 0;
}

/* FIPS 180-4 SHA-256 constants and compression */
constexpr uint32_t kSha256K[64] = {
    0x428a2f98U, 0x71374491U, 0xb5c0fbcfU, 0xe9b5dba5U, 0x3956c25bU, 0x59f111f1U, 0x923f82a4U, 0xab1c5ed5U,
    0xd807aa98U, 0x12835b01U, 0x243185beU, 0x550c7dc3U, 0x72be5d74U, 0x80deb1feU, 0x9bdc06a7U, 0xc19bf174U,
    0xe49b69c1U, 0xefbe4786U, 0x0fc19dc6U, 0x240ca1ccU, 0x2de92c6fU, 0x4a7484aaU, 0x5cb0a9dcU, 0x76f988daU,
    0x983e5152U, 0xa831c66dU, 0xb00327c8U, 0xbf597fc7U, 0xc6e00bf3U, 0xd5a79147U, 0x06ca6351U, 0x14292967U,
    0x27b70a85U, 0x2e1b2138U, 0x4d2c6dfcU, 0x53380d13U, 0x650a7354U, 0x766a0abbU, 0x81c2c92eU, 0x92722c85U,
    0xa2bfe8a1U, 0xa81a664bU, 0xc24b8b70U, 0xc76c51a3U, 0xd192e819U, 0xd6990624U, 0xf40e3585U, 0x106aa070U,
    0x19a4c116U, 0x1e376c08U, 0x2748774cU, 0x34b0bcb5U, 0x391c0cb3U, 0x4ed8aa4aU, 0x5b9cca4fU, 0x682e6ff3U,
    0x748f82eeU, 0x78a5636fU, 0x84c87814U, 0x8cc70208U, 0x90befffaU, 0xa4506cebU, 0xbef9a3f7U, 0xc67178f2U
};

inline uint32_t rotr32(uint32_t x, uint32_t n) noexcept {
    return (x >> n) | (x << (32U - n));
}

void sha256_compress(uint32_t st[8], const uint8_t blk[64]) noexcept {
    uint32_t w[64];
    for (int i = 0; i < 16; ++i) {
        w[i] = (static_cast<uint32_t>(blk[4 * i]) << 24) |
               (static_cast<uint32_t>(blk[4 * i + 1]) << 16) |
               (static_cast<uint32_t>(blk[4 * i + 2]) << 8) |
               static_cast<uint32_t>(blk[4 * i + 3]);
    }
    for (int i = 16; i < 64; ++i) {
        const uint32_t s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
        const uint32_t s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = st[0], b = st[1], c = st[2], d = st[3];
    uint32_t e = st[4], f = st[5], g = st[6], h = st[7];
    for (int i = 0; i < 64; ++i) {
        const uint32_t s1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        const uint32_t ch = (e & f) ^ ((~e) & g);
        const uint32_t t1 = h + s1 + ch + kSha256K[i] + w[i];
        const uint32_t s0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        const uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        const uint32_t t2 = s0 + maj;
        h = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    st[0] += a; st[1] += b; st[2] += c; st[3] += d;
    st[4] += e; st[5] += f; st[6] += g; st[7] += h;
}

} /* anonymous namespace */

extern "C" {

PIC_API int32_t pic_has_avx512f(void) {
    return has_avx512f_cached() ? 1 : 0;
}

PIC_API uint64_t pic_splitmix64_scalar(uint64_t x) {
    return splitmix64_impl(x);
}

PIC_API uint64_t pic_mix2_scalar(uint64_t tag, uint64_t a, uint64_t b) {
    return mix2_impl(tag, a, b);
}

PIC_API int32_t pic_canonical_hash_batch_scalar(
    uint32_t total_nodes,
    uint32_t level0_end,
    uint32_t num_interior_levels,
    const uint32_t* interior_level_ends,
    const uint64_t* tags,
    const uint64_t* op_a,
    const uint64_t* op_b,
    uint32_t num_roots,
    const uint32_t* root_slots,
    uint64_t* scratch_hashes,
    uint64_t* out_root_hashes
) {
    const int32_t vrc = validate_hash_batch_header(
        total_nodes, level0_end, num_interior_levels, interior_level_ends,
        tags, op_a, op_b, num_roots, root_slots, out_root_hashes
    );
    if (vrc != 0) {
        return vrc;
    }

    std::vector<uint64_t> local_scratch;
    uint64_t* h = scratch_hashes;
    if (!h) {
        local_scratch.resize(total_nodes);
        h = local_scratch.data();
    }
    h[0] = 0ULL;
    h[1] = PIC_UNARY_PAD;

#if defined(_MSC_VER)
#pragma loop(no_vector)
#endif
    for (uint32_t i = 2U; i < level0_end; ++i) {
        h[i] = mix2_impl(tags[i], op_a[i], op_b[i]);
    }
    uint32_t start = level0_end;
    for (uint32_t lvl = 0U; lvl < num_interior_levels; ++lvl) {
        const uint32_t end = interior_level_ends[lvl];
        const uint64_t bound = static_cast<uint64_t>(start);
#if defined(_MSC_VER)
#pragma loop(no_vector)
#endif
        for (uint32_t i = start; i < end; ++i) {
            const uint64_t ia = op_a[i];
            const uint64_t ib = op_b[i];
            if (ia >= bound || ib >= bound) {
                return -3;
            }
            h[i] = mix2_impl(tags[i], h[ia], h[ib]);
        }
        start = end;
    }
#if defined(_MSC_VER)
#pragma loop(no_vector)
#endif
    for (uint32_t r = 0U; r < num_roots; ++r) {
        const uint32_t slot = root_slots[r];
        if (slot >= total_nodes) {
            return -4;
        }
        out_root_hashes[r] = h[slot];
    }
    return 0;
}

PIC_API int32_t pic_canonical_hash_batch_avx512(
    uint32_t total_nodes,
    uint32_t level0_end,
    uint32_t num_interior_levels,
    const uint32_t* interior_level_ends,
    const uint64_t* tags,
    const uint64_t* op_a,
    const uint64_t* op_b,
    uint32_t num_roots,
    const uint32_t* root_slots,
    uint64_t* scratch_hashes,
    uint64_t* out_root_hashes
) {
#if PIC_COMPILE_AVX512F
    if (!has_avx512f_cached()) {
        return pic_canonical_hash_batch_scalar(
            total_nodes, level0_end, num_interior_levels, interior_level_ends,
            tags, op_a, op_b, num_roots, root_slots, scratch_hashes, out_root_hashes
        );
    }

    const int32_t vrc = validate_hash_batch_header(
        total_nodes, level0_end, num_interior_levels, interior_level_ends,
        tags, op_a, op_b, num_roots, root_slots, out_root_hashes
    );
    if (vrc != 0) {
        return vrc;
    }

    std::vector<uint64_t> local_scratch;
    uint64_t* h = scratch_hashes;
    if (!h) {
        local_scratch.resize(total_nodes);
        h = local_scratch.data();
    }
    h[0] = 0ULL;
    h[1] = PIC_UNARY_PAD;

    const __m512i vc1 = _mm512_set1_epi64(static_cast<long long>(PIC_MIX_C1));
    const __m512i vc2 = _mm512_set1_epi64(static_cast<long long>(PIC_MIX_C2));
    const __m512i m1_lo = _mm512_set1_epi64(static_cast<long long>(PIC_SPLITMIX_M1));
    const __m512i m1_hi = _mm512_srli_epi64(m1_lo, 32);
    const __m512i m2_lo = _mm512_set1_epi64(static_cast<long long>(PIC_SPLITMIX_M2));
    const __m512i m2_hi = _mm512_srli_epi64(m2_lo, 32);
    const __m512i vzero = _mm512_setzero_si512();

    /* Level 0: immediate leaves & sort tags with contiguous 64-byte SIMD loads/stores */
    uint32_t i = 2U;
    for (; i + 8U <= level0_end; i += 8U) {
        const __m512i vt = _mm512_loadu_si512(reinterpret_cast<const void*>(tags + i));
        const __m512i va = _mm512_loadu_si512(reinterpret_cast<const void*>(op_a + i));
        const __m512i vb = _mm512_loadu_si512(reinterpret_cast<const void*>(op_b + i));
        const __m512i vr = mix2_avx512f(vt, va, vb, vc1, vc2, m1_lo, m1_hi, m2_lo, m2_hi);
        _mm512_storeu_si512(reinterpret_cast<void*>(h + i), vr);
    }
    if (i < level0_end) {
        const uint32_t rem = level0_end - i;
        const __mmask8 km = static_cast<__mmask8>((1U << rem) - 1U);
        const __m512i vt = _mm512_maskz_loadu_epi64(km, tags + i);
        const __m512i va = _mm512_maskz_loadu_epi64(km, op_a + i);
        const __m512i vb = _mm512_maskz_loadu_epi64(km, op_b + i);
        const __m512i vr = mix2_avx512f(vt, va, vb, vc1, vc2, m1_lo, m1_hi, m2_lo, m2_hi);
        _mm512_mask_storeu_epi64(h + i, km, vr);
    }

    /* Interior levels: SIMD bounds-checked acyclic child gathers via VPGATHERQQ */
    uint32_t start = level0_end;
    for (uint32_t lvl = 0U; lvl < num_interior_levels; ++lvl) {
        const uint32_t end = interior_level_ends[lvl];
        const __m512i vbound = _mm512_set1_epi64(static_cast<long long>(start));
        uint32_t j = start;
        for (; j + 8U <= end; j += 8U) {
            const __m512i vt = _mm512_loadu_si512(reinterpret_cast<const void*>(tags + j));
            const __m512i vidx_a = _mm512_loadu_si512(reinterpret_cast<const void*>(op_a + j));
            const __m512i vidx_b = _mm512_loadu_si512(reinterpret_cast<const void*>(op_b + j));
            const __mmask8 ok_a = _mm512_cmplt_epu64_mask(vidx_a, vbound);
            const __mmask8 ok_b = _mm512_cmplt_epu64_mask(vidx_b, vbound);
            if ((ok_a & ok_b) != 0xFFU) {
                return -3;
            }
            const __m512i va = _mm512_i64gather_epi64(vidx_a, reinterpret_cast<const void*>(h), 8);
            const __m512i vb = _mm512_i64gather_epi64(vidx_b, reinterpret_cast<const void*>(h), 8);
            const __m512i vr = mix2_avx512f(vt, va, vb, vc1, vc2, m1_lo, m1_hi, m2_lo, m2_hi);
            _mm512_storeu_si512(reinterpret_cast<void*>(h + j), vr);
        }
        if (j < end) {
            const uint32_t rem = end - j;
            const __mmask8 km = static_cast<__mmask8>((1U << rem) - 1U);
            const __m512i vt = _mm512_maskz_loadu_epi64(km, tags + j);
            const __m512i vidx_a = _mm512_maskz_loadu_epi64(km, op_a + j);
            const __m512i vidx_b = _mm512_maskz_loadu_epi64(km, op_b + j);
            const __mmask8 ok_a = _mm512_mask_cmplt_epu64_mask(km, vidx_a, vbound);
            const __mmask8 ok_b = _mm512_mask_cmplt_epu64_mask(km, vidx_b, vbound);
            if ((ok_a & ok_b) != km) {
                return -3;
            }
            const __m512i va = _mm512_mask_i64gather_epi64(vzero, km, vidx_a, reinterpret_cast<const void*>(h), 8);
            const __m512i vb = _mm512_mask_i64gather_epi64(vzero, km, vidx_b, reinterpret_cast<const void*>(h), 8);
            const __m512i vr = mix2_avx512f(vt, va, vb, vc1, vc2, m1_lo, m1_hi, m2_lo, m2_hi);
            _mm512_mask_storeu_epi64(h + j, km, vr);
        }
        start = end;
    }

    /* Gather root hashes 8-wide with SIMD bounds check */
    const __m512i vtotal = _mm512_set1_epi64(static_cast<long long>(total_nodes));
    uint32_t r = 0U;
    for (; r + 8U <= num_roots; r += 8U) {
        const __m256i vslot32 = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(root_slots + r));
        const __m512i vslot64 = _mm512_cvtepu32_epi64(vslot32);
        if (_mm512_cmplt_epu64_mask(vslot64, vtotal) != 0xFFU) {
            return -4;
        }
        const __m512i vr = _mm512_i32gather_epi64(vslot32, reinterpret_cast<const void*>(h), 8);
        _mm512_storeu_si512(reinterpret_cast<void*>(out_root_hashes + r), vr);
    }
    for (; r < num_roots; ++r) {
        const uint32_t slot = root_slots[r];
        if (slot >= total_nodes) {
            return -4;
        }
        out_root_hashes[r] = h[slot];
    }
    return 0;
#else
    return pic_canonical_hash_batch_scalar(
        total_nodes, level0_end, num_interior_levels, interior_level_ends,
        tags, op_a, op_b, num_roots, root_slots, scratch_hashes, out_root_hashes
    );
#endif
}

PIC_API int32_t pic_dedup_buckets_scalar(
    const uint64_t* hashes,
    uint32_t count,
    uint32_t* out_cluster_ids,
    PicDedupStats* out_stats
) {
    if (!out_stats) {
        return -1;
    }
    std::memset(out_stats, 0, sizeof(PicDedupStats));
    out_stats->total_count = count;
    if (count == 0U) {
        out_stats->bucket_digest = mix2_impl(0x301ULL, 0ULL, 0ULL);
        return 0;
    }
    if (!hashes) {
        return -1;
    }

    size_t cap = 16U;
    while (cap < static_cast<size_t>(count) * 2U) {
        cap <<= 1U;
    }
    const size_t mask = cap - 1U;

    std::vector<uint64_t> keys(cap, 0ULL);
    std::vector<uint32_t> counts(cap, 0U);
    std::vector<uint32_t> cids(cap, 0U);
    std::vector<uint8_t> occ(cap, 0U);

    uint32_t unique_count = 0U;
    uint32_t probes = 0U;

    for (uint32_t i = 0U; i < count; ++i) {
        const uint64_t k = hashes[i];
        size_t pos = static_cast<size_t>(k ^ (k >> 33)) & mask;
        for (;;) {
            ++probes;
            if (!occ[pos]) {
                occ[pos] = 1U;
                keys[pos] = k;
                counts[pos] = 1U;
                const uint32_t cid = unique_count++;
                cids[pos] = cid;
                if (out_cluster_ids) {
                    out_cluster_ids[i] = cid;
                }
                break;
            }
            if (keys[pos] == k) {
                ++counts[pos];
                if (out_cluster_ids) {
                    out_cluster_ids[i] = cids[pos];
                }
                break;
            }
            pos = (pos + 1U) & mask;
        }
    }

    uint32_t dup_clusters = 0U;
    uint32_t max_cluster = 0U;
    uint64_t sum_acc = 0ULL;
    uint64_t xor_acc = 0ULL;
    for (size_t pos = 0U; pos < cap; ++pos) {
        if (occ[pos]) {
            const uint32_t c = counts[pos];
            if (c >= 2U) {
                ++dup_clusters;
            }
            if (c > max_cluster) {
                max_cluster = c;
            }
            const uint64_t entry = mix2_impl(0x300ULL, keys[pos], static_cast<uint64_t>(c));
            sum_acc += entry;
            xor_acc ^= entry;
        }
    }

    out_stats->unique_count = unique_count;
    out_stats->duplicate_clusters = dup_clusters;
    out_stats->duplicate_theorems = count - unique_count;
    out_stats->max_cluster_size = max_cluster;
    out_stats->hash_probes = probes;
    out_stats->bucket_digest = mix2_impl(0x301ULL, sum_acc, xor_acc);
    return 0;
}

PIC_API int32_t pic_dedup_buckets_avx512(
    const uint64_t* hashes,
    uint32_t count,
    uint32_t* out_cluster_ids,
    PicDedupStats* out_stats
) {
#if PIC_COMPILE_AVX512F
    if (!has_avx512f_cached()) {
        return pic_dedup_buckets_scalar(hashes, count, out_cluster_ids, out_stats);
    }
    if (!out_stats) {
        return -1;
    }
    std::memset(out_stats, 0, sizeof(PicDedupStats));
    out_stats->total_count = count;
    if (count == 0U) {
        out_stats->bucket_digest = mix2_impl(0x301ULL, 0ULL, 0ULL);
        return 0;
    }
    if (!hashes) {
        return -1;
    }

    /* 8-wide 64-byte cache-line group table probed in 1 AVX-512 instruction per group */
    size_t cap = 16U;
    while (cap < static_cast<size_t>(count) * 2U) {
        cap <<= 1U;
    }
    const size_t num_groups = cap >> 3U;
    const size_t group_mask = num_groups - 1U;

    auto keys = alloc_aligned_u64(cap);
    if (!keys) {
        return -2;
    }
    std::vector<uint32_t> counts(cap, 0U);
    std::vector<uint32_t> cids(cap, 0U);
    std::vector<uint8_t> group_occ(num_groups, 0U);

    uint32_t unique_count = 0U;
    uint32_t probes = 0U;

    for (uint32_t i = 0U; i < count; ++i) {
        const uint64_t k = hashes[i];
        const __m512i vtarget = _mm512_set1_epi64(static_cast<long long>(k));
        size_t g = static_cast<size_t>(k ^ (k >> 33)) & group_mask;

        for (;;) {
            ++probes;
            const uint8_t occ = group_occ[g];
            const size_t base = g << 3U;
            if (occ != 0U) {
                const __m512i vkeys = _mm512_load_si512(reinterpret_cast<const void*>(keys.get() + base));
                const __mmask8 match = _mm512_mask_cmpeq_epi64_mask(static_cast<__mmask8>(occ), vkeys, vtarget);
                if (match != 0U) {
                    const size_t slot = base + ctz_u32(static_cast<uint32_t>(match));
                    ++counts[slot];
                    if (out_cluster_ids) {
                        out_cluster_ids[i] = cids[slot];
                    }
                    break;
                }
            }
            if (occ != 0xFFU) {
                const uint32_t lane = ctz_u32(static_cast<uint32_t>(static_cast<uint8_t>(~occ)));
                const size_t slot = base + lane;
                group_occ[g] = static_cast<uint8_t>(occ | (1U << lane));
                keys[slot] = k;
                counts[slot] = 1U;
                const uint32_t cid = unique_count++;
                cids[slot] = cid;
                if (out_cluster_ids) {
                    out_cluster_ids[i] = cid;
                }
                break;
            }
            g = (g + 1U) & group_mask;
        }
    }

    uint32_t dup_clusters = 0U;
    uint32_t max_cluster = 0U;
    uint64_t sum_acc = 0ULL;
    uint64_t xor_acc = 0ULL;

    const __m512i vc1 = _mm512_set1_epi64(static_cast<long long>(PIC_MIX_C1));
    const __m512i vc2 = _mm512_set1_epi64(static_cast<long long>(PIC_MIX_C2));
    const __m512i m1_lo = _mm512_set1_epi64(static_cast<long long>(PIC_SPLITMIX_M1));
    const __m512i m1_hi = _mm512_srli_epi64(m1_lo, 32);
    const __m512i m2_lo = _mm512_set1_epi64(static_cast<long long>(PIC_SPLITMIX_M2));
    const __m512i m2_hi = _mm512_srli_epi64(m2_lo, 32);
    const __m512i vtag_entry = _mm512_set1_epi64(0x300LL);

    alignas(64) uint64_t entry_buf[8];
    for (size_t g = 0U; g < num_groups; ++g) {
        const uint8_t occ = group_occ[g];
        if (occ == 0U) {
            continue;
        }
        const size_t base = g << 3U;
        const __m512i vkeys = _mm512_load_si512(reinterpret_cast<const void*>(keys.get() + base));
        const __m256i vc32 = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(counts.data() + base));
        const __m512i vcnt = _mm512_cvtepu32_epi64(vc32);
        const __m512i vent = mix2_avx512f(vtag_entry, vkeys, vcnt, vc1, vc2, m1_lo, m1_hi, m2_lo, m2_hi);
        _mm512_store_si512(reinterpret_cast<void*>(entry_buf), vent);

        uint32_t m = static_cast<uint32_t>(occ);
        while (m != 0U) {
            const uint32_t lane = ctz_u32(m);
            m &= (m - 1U);
            const uint32_t c = counts[base + lane];
            if (c >= 2U) {
                ++dup_clusters;
            }
            if (c > max_cluster) {
                max_cluster = c;
            }
            sum_acc += entry_buf[lane];
            xor_acc ^= entry_buf[lane];
        }
    }

    out_stats->unique_count = unique_count;
    out_stats->duplicate_clusters = dup_clusters;
    out_stats->duplicate_theorems = count - unique_count;
    out_stats->max_cluster_size = max_cluster;
    out_stats->hash_probes = probes;
    out_stats->bucket_digest = mix2_impl(0x301ULL, sum_acc, xor_acc);
    return 0;
#else
    return pic_dedup_buckets_scalar(hashes, count, out_cluster_ids, out_stats);
#endif
}

PIC_API int32_t pic_verify_repo_dag_avx512(
    uint32_t num_nodes,
    const uint32_t* node_ids,
    const uint8_t* statuses,
    const uint64_t* src_hashes,
    const uint64_t* dst_hashes,
    const uint8_t* compiled_ok,
    const uint32_t* sorry_counts,
    const uint32_t* dep_offsets,
    const uint32_t* dep_upstream_ids,
    const uint64_t* dep_pinned_hashes,
    uint64_t* out_merkle_hashes,
    uint32_t* out_topo_ranks,
    uint8_t* out_node_flags,
    PicDagSummary* out_summary
) {
    return verify_repo_dag_impl(
        true, num_nodes, node_ids, statuses, src_hashes, dst_hashes,
        compiled_ok, sorry_counts, dep_offsets, dep_upstream_ids, dep_pinned_hashes,
        out_merkle_hashes, out_topo_ranks, out_node_flags, out_summary
    );
}

PIC_API int32_t pic_verify_repo_dag_scalar(
    uint32_t num_nodes,
    const uint32_t* node_ids,
    const uint8_t* statuses,
    const uint64_t* src_hashes,
    const uint64_t* dst_hashes,
    const uint8_t* compiled_ok,
    const uint32_t* sorry_counts,
    const uint32_t* dep_offsets,
    const uint32_t* dep_upstream_ids,
    const uint64_t* dep_pinned_hashes,
    uint64_t* out_merkle_hashes,
    uint32_t* out_topo_ranks,
    uint8_t* out_node_flags,
    PicDagSummary* out_summary
) {
    return verify_repo_dag_impl(
        false, num_nodes, node_ids, statuses, src_hashes, dst_hashes,
        compiled_ok, sorry_counts, dep_offsets, dep_upstream_ids, dep_pinned_hashes,
        out_merkle_hashes, out_topo_ranks, out_node_flags, out_summary
    );
}

PIC_API int32_t pic_sha256_canonical(
    const uint8_t* data,
    size_t len,
    uint8_t out_digest[32]
) {
    if (!out_digest || (len > 0U && !data)) {
        return -1;
    }
    uint32_t st[8] = {
        0x6a09e667U, 0xbb67ae85U, 0x3c6ef372U, 0xa54ff53aU,
        0x510e527fU, 0x9b05688cU, 0x1f83d9abU, 0x5be0cd19U
    };

    size_t offset = 0U;
    while (offset + 64U <= len) {
        sha256_compress(st, data + offset);
        offset += 64U;
    }

    uint8_t tail[128];
    std::memset(tail, 0, sizeof(tail));
    const size_t rem = len - offset;
    if (rem > 0U) {
        std::memcpy(tail, data + offset, rem);
    }
    tail[rem] = 0x80U;
    const size_t total_tail = (rem < 56U) ? 64U : 128U;
    const uint64_t bit_len = static_cast<uint64_t>(len) * 8ULL;
    for (int i = 0; i < 8; ++i) {
        tail[total_tail - 8U + static_cast<size_t>(i)] =
            static_cast<uint8_t>((bit_len >> (56 - 8 * i)) & 0xFFULL);
    }
    sha256_compress(st, tail);
    if (total_tail == 128U) {
        sha256_compress(st, tail + 64);
    }

    for (int i = 0; i < 8; ++i) {
        out_digest[4 * i]     = static_cast<uint8_t>((st[i] >> 24) & 0xFFU);
        out_digest[4 * i + 1] = static_cast<uint8_t>((st[i] >> 16) & 0xFFU);
        out_digest[4 * i + 2] = static_cast<uint8_t>((st[i] >> 8) & 0xFFU);
        out_digest[4 * i + 3] = static_cast<uint8_t>(st[i] & 0xFFU);
    }
    return 0;
}

PIC_API int32_t pic_sha256_hex(
    const uint8_t* data,
    size_t len,
    char out_hex[65]
) {
    if (!out_hex) {
        return -1;
    }
    uint8_t digest[32];
    const int32_t rc = pic_sha256_canonical(data, len, digest);
    if (rc != 0) {
        return rc;
    }
    static constexpr char kHex[] = "0123456789abcdef";
    for (int i = 0; i < 32; ++i) {
        out_hex[2 * i]     = kHex[(digest[i] >> 4) & 0x0FU];
        out_hex[2 * i + 1] = kHex[digest[i] & 0x0FU];
    }
    out_hex[64] = '\0';
    return 0;
}

} /* extern "C" */

#if defined(_MSC_VER)
  #pragma float_control(pop)
#endif
