#ifndef PROOFINDEXCERT_AVX512_H
#define PROOFINDEXCERT_AVX512_H

#include <stddef.h>
#include <stdint.h>

#if defined(_MSC_VER)
  #pragma float_control(precise, on, push)
  #pragma fp_contract(off)
  #ifdef PROOFINDEXCERT_BUILDING_DLL
    #define PIC_API __declspec(dllexport)
  #else
    #define PIC_API __declspec(dllimport)
  #endif
#else
  #if defined(__clang__)
    #pragma STDC FP_CONTRACT OFF
  #elif defined(__GNUC__)
    #pragma GCC optimize("fp-contract=off")
  #endif
  #define PIC_API __attribute__((visibility("default")))
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* Exact domain-separation constants matching Lean 4.37.0 ProofIndexCert.IR */
#define PIC_MIX_C1          0x9e3779b97f4a7c15ULL
#define PIC_MIX_C2          0x517cc1b727220a95ULL
#define PIC_SPLITMIX_M1     0xbf58476d1ce4e5b9ULL
#define PIC_SPLITMIX_M2     0x94d049bb133111ebULL
#define PIC_UNARY_PAD       0x6a09e667f3bcc908ULL

/* ThmExpr op tags */
#define PIC_TAG_TOP         0x00ULL
#define PIC_TAG_BOT         0x01ULL
#define PIC_TAG_BVAR        0x02ULL
#define PIC_TAG_ATOM        0x03ULL
#define PIC_TAG_NATLIT      0x04ULL
#define PIC_TAG_NEG         0x05ULL
#define PIC_TAG_AND         0x06ULL
#define PIC_TAG_OR          0x07ULL
#define PIC_TAG_IMP         0x08ULL
#define PIC_TAG_EQ          0x09ULL
#define PIC_TAG_ADD         0x0AULL
#define PIC_TAG_SUB         0x0BULL
#define PIC_TAG_DIV         0x0CULL
#define PIC_TAG_FORALL      0x0DULL

/* SortTag tags */
#define PIC_SORT_PROP       0x100ULL
#define PIC_SORT_NAT        0x101ULL
#define PIC_SORT_INT        0x102ULL
#define PIC_SORT_UINT32     0x103ULL
#define PIC_SORT_BOOL       0x104ULL
#define PIC_SORT_DEPFAMILY  0x105ULL

/* RepoDAG Merkle tags */
#define PIC_DAG_NODE_BASE   0x200ULL
#define PIC_DAG_DEP_FOLD    0x201ULL
#define PIC_DAG_DEP_PIN     0x202ULL
#define PIC_DAG_HASH_PAIR   0x203ULL
#define PIC_DAG_REPO_FOLD   0x204ULL

/* Node status codes */
#define PIC_STATUS_PENDING  0U
#define PIC_STATUS_FROZEN   1U

/* Per-node verification flag bits */
#define PIC_FLAG_COMPILED_CLEAN    0x01U
#define PIC_FLAG_SPEC_ALIGNED      0x02U
#define PIC_FLAG_UPSTREAMS_FROZEN  0x04U
#define PIC_FLAG_CASCADE_CLEAN     0x08U

typedef struct PicDedupStats {
    uint32_t total_count;
    uint32_t unique_count;
    uint32_t duplicate_clusters;
    uint32_t duplicate_theorems;
    uint32_t max_cluster_size;
    uint32_t hash_probes;
    uint64_t bucket_digest;
} PicDedupStats;

typedef struct PicDagSummary {
    uint32_t num_nodes;
    uint32_t num_edges;
    uint8_t  is_acyclic;
    uint8_t  all_upstreams_frozen_matched;
    uint8_t  all_compiled_clean;
    uint8_t  all_semantically_aligned;
    uint32_t unaligned_count;
    uint32_t drift_or_unfrozen_count;
    uint32_t missing_upstream_count;
    uint32_t cycle_node_count;
    uint64_t repo_merkle_digest;
} PicDagSummary;

/* Runtime CPUID detection for AVX-512F + OS ZMM state support. */
PIC_API int32_t pic_has_avx512f(void);

/* Scalar bit-exact primitives matching ProofIndexCert.IR.splitMix64 & mix2. */
PIC_API uint64_t pic_splitmix64_scalar(uint64_t x);
PIC_API uint64_t pic_mix2_scalar(uint64_t tag, uint64_t a, uint64_t b);

/* Level-ordered bottom-up Merkle AST batch hashing.
 *
 * Slot conventions:
 *   slot 0 = 0ULL (sentinel zero)
 *   slot 1 = PIC_UNARY_PAD (0x6a09e667f3bcc908ULL)
 *   slots [2, level0_end): immediate leaves / SortTag nodes (op_a, op_b are raw u64)
 *   slots [level0_end, total_nodes): interior nodes partitioned by interior_level_ends
 *       where op_a[i] < level_start and op_b[i] < level_start are child slot indices.
 *
 * Returns 0 on success, negative error code on invalid/cyclic batch.
 */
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
);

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
);

/* High-throughput duplicate-theorem bucketing and order-independent bucket digest. */
PIC_API int32_t pic_dedup_buckets_avx512(
    const uint64_t* hashes,
    uint32_t count,
    uint32_t* out_cluster_ids,
    PicDedupStats* out_stats
);

PIC_API int32_t pic_dedup_buckets_scalar(
    const uint64_t* hashes,
    uint32_t count,
    uint32_t* out_cluster_ids,
    PicDedupStats* out_stats
);

/* FormalWeaver topological rank, frozen-upstream & Merkle-hash cascade DAG verifier. */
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
);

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
);

/* Canonical FIPS 180-4 SHA-256 digest (binary 32 B and lowercase 64-char hex + NUL). */
PIC_API int32_t pic_sha256_canonical(
    const uint8_t* data,
    size_t len,
    uint8_t out_digest[32]
);

PIC_API int32_t pic_sha256_hex(
    const uint8_t* data,
    size_t len,
    char out_hex[65]
);

#ifdef __cplusplus
}
#endif

#if defined(_MSC_VER)
  #pragma float_control(pop)
#endif

#endif /* PROOFINDEXCERT_AVX512_H */
