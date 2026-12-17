# ProofIndexCert (`v1.0.0`)

**Proof-Carrying Modulo-Rewrite & Binder-Permutation Theorem Equivalence Hashing, Rewrite-Driven SMT-LIB Compilation & Dependency-Aware Formal Repository Alignment Certifier**

`ProofIndexCert` unifies four formal-ecosystem soundness laws inside a single Pure-`Init` Lean `4.37.0` proof tower (`63` audited public theorems, `0` Mathlib, `0` `sorryAx`, `0` `native_decide`, `0` `Classical.choice` on the constructive core), a fail-closed Z3 symbolic verifier (`16/16`), and a zero-dependency zero-FMA `C++20/AVX-512` native engine (`proofindexcert_avx512.dll`), closed by `EmitGoldenVectors.lean` 3-way semantic-fidelity parity (`0` mismatches):

| Law | Formal Guarantee | Refuted Bug Class (`SAT` / Kernel Witnesses) |
| :---: | :--- | :--- |
| **`PI1`** | Confluent De Bruijn $\alpha$-normalization, currying/uncurrying, $x \notin \mathrm{FV}(B)$-guarded binder permutation, and `And`/`Or`/`Eq`/`Add` canonical hashing (`arXiv:2611.29603`) | **`BUG1a`:** Illegal dependent-binder swap `(n : Nat) -> (v : Vec n)`. **`BUG1b`:** Non-commutative `Imp`/`Sub`/`Div` merge. |
| **`PI2`** | `Smtlink 3` rewrite-driven typed SMT-LIB2 lowering (`Nat`/`UInt32`/`Int`/`Bool`) with explicit truncation, wraparound, and `y != 0` guard discharge (`arXiv:2612.05749`) | **`BUG2a`:** Dropped `Nat` truncation `(0 - 1) + 1 = 1 != 0`. **`BUG2b`:** Dropped `UInt32` wraparound `1 + (2^32 - 1) = 0`. **`BUG2c`:** Dropped `div 0`. |
| **`PI3`** | `FormalWeaver` topological rank acyclicity, frozen-upstream Merkle-DAG preservation, and canonical `PI1` spec-hash semantic alignment (`arXiv:2611.40218`) | **`BUG3a`:** Spec-weakening cheats (`False -> (P /\ Q)`, conjunction drop) compiling `0 sorry`. **`BUG3b`:** Upstream hash drift (`101 -> 202`). |
| **`PI4`** | Mandatory `SAT(H)` hypothesis-inhabitation anti-vacuity gate before accepting `UNSAT(H /\ ~phi)` + 3-way `SCI=∞` closure (`arXiv:2610.08144`) | **`BUG4`:** Contradictory hypotheses `x > 5 /\ x < 3` trivially yielding spurious `UNSAT` for `False`. |

---

## Verified Proof, Parity & Benchmark Results (`0 B` GPU)

- **Pure-`Init` Lean `4.37.0` Tower (`lean/`):** `6` modules, **`63` public theorems** audited in `VerifyAxioms.lean` (`26` headline challenges pinned with `#guard_msgs` in `Challenge.lean`), `0` Mathlib, `0` `sorryAx`, `0` `native_decide`, `0` `Lean.ofReduceBool`, `0` `bv_decide`, `0` `grind`, `0` `Classical.choice` across `SmtRewriteLower`, `RepoDAGAlignment`, and `AntiVacuityGuard`.
- **Palomar 5-Kernel Paranoid Audit:** Passed (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`, `0` violations).
- **Negative Kernel Controls (`lean/neg/neg_01..neg_10.lean`):** **`10 / 10`** fail genuine Lean kernel elaboration (`rc = 1`).
- **Z3 Symbolic Verification (`proofs/symbolic/verify_proofindexcert_z3.py`):** **`16 / 16`** checks pass (`0` `z3.unknown` accepts, Z3 `5.5.0`).
- **Cohort A (`artifacts/phase1_report.json`):** **`100%` 3-way bit-exact parity** (`Lean 4.37.0 <-> Python/Z3 <-> C++20/AVX-512` across `15/15` pair cases, `4/4` DAG nodes, and SHA-256 sidecar `18841caa1c9d...`, `0` mismatches) + **`24 / 24`** structured indexing, `Smtlink 3`, and Flocq-style `FormalWeaver` suites (`0%` false-positive merges).
- **Cohort B (Channel-1 Read-Only Audit + `200,000`-Theorem Zen 5 AVX-512 Benchmark):**
  - Strictly read-only audit (`0` writes): `12` Constellation Lean `4.37.0` repos (`1,160` theorems, `12/12` acyclic module DAGs), `72` bounded non-recursive `mathlib4/Mathlib` files across `26` domains (`1,892` theorems), and `4` local SQLite formal shelves opened via `?mode=ro&immutable=1` (`92,253` chunks, `unchanged_mtime_and_size = true`).
  - Quiescent Ryzen 7 9800X3D (`200,000` theorems / `1,649,948` Merkle nodes, `0` mismatches, `n_boot = 5,000` paired cluster-bootstrap 95% CIs):
    - **200k Merkle Batch Hash:** `3.450 ms` AVX-512 (**`57.97M` theorems/sec**, **`478.23M` nodes/sec**) vs `6.535 ms` C++20 Scalar (**`1.89x`**, 95% CI `[1.58x, 2.24x]`) vs `3,832.8 ms` Python (**`1,111x`**).
    - **200k Duplicate Bucketing:** `3.714 ms` AVX-512 vs `3.867 ms` C++20 Scalar (`1.04x`) vs `491.9 ms` Python (**`132x`**), `0` bucket digest mismatches.
    - **2,048-Node FormalWeaver DAG Verifier (`6,105` edges):** `5.848 ms` AVX-512 vs `6.331 ms` C++20 Scalar (**`1.08x`**, 95% CI `[1.02x, 1.33x]`) vs `38.6 ms` Python (**`6.6x`**).
- **Cohort C (Adversarial Red-Team Matrix):** **`12 / 12`** attacks (`ATK-01..ATK-12`) blocked fail-closed.

---

## Quickstart

```bash
# 1. Build Lean 4.37.0 proof tower, audit axioms & emit golden vectors (sequential)
lake -d lean build
(cd lean && lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean)
(cd lean && lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean)

# 2. Install Python environment & run Z3, 3-way verifier, and test suite
uv sync --extra dev
uv run --no-sync python proofs/symbolic/verify_proofindexcert_z3.py
uv run --no-sync proofindexcert verify-golden
uv run --no-sync python -m pytest -v
```

### Drop-In Python API (`Law 5A1`)

```python
from proofindexcert import (
    SmtTerm,
    SortTag,
    ThmExpr,
    canonical_theorem_hash,
    compile_to_smtlib_certified,
    find_duplicate_theorems,
    verify_repo_translation_dag,
)

# PI1: Modulo-rewrite & binder-permutation canonical hash
e1 = ThmExpr.imp_e(ThmExpr.and_e(ThmExpr.atom(0), ThmExpr.atom(1)), ThmExpr.atom(2))
e2 = ThmExpr.imp_e(ThmExpr.atom(1), ThmExpr.imp_e(ThmExpr.atom(0), ThmExpr.atom(2)))
h1, _ = canonical_theorem_hash(e1)
h2, _ = canonical_theorem_hash(e2)
assert h1 == h2

# PI2 + PI4: Smtlink-3 guarded compilation with mandatory SAT(H) anti-vacuity gate
a, b = SmtTerm.var("a", "Nat"), SmtTerm.var("b", "Nat")
receipt = compile_to_smtlib_certified(
    variables={"a": "Nat", "b": "Nat"},
    hypotheses=[SmtTerm.ge(a, b)],
    goal=SmtTerm.eq(SmtTerm.add(SmtTerm.sub(a, b), b), a),
)
assert receipt.status == "CERTIFIED_VALID" and receipt.anti_vacuity_sat
```

---

## Repository Layout

- `lean/ProofIndexCert/` — 6 Pure-`Init` Lean `4.37.0` modules (`ThmExprIR`, `RewriteHash`, `SmtRewriteLower`, `RepoDAGAlignment`, `AntiVacuityGuard`, `GoldenAndChallenge`).
- `lean/{VerifyAxioms,EmitGoldenVectors,Challenge}.lean` + `lean/neg/neg_01..neg_10.lean` — axiom audit, golden-vector emitter, Palomar challenge, and 10 negative controls.
- `proofs/symbolic/verify_proofindexcert_z3.py` — fail-closed Z3 `PI1`–`PI4` & `BUG1a`–`BUG4` verification suite.
- `csrc/proofindexcert_avx512.{h,cpp}` — zero-dep zero-FMA `C++20/AVX-512` Merkle hasher, duplicate bucketer, DAG verifier & FIPS 180-4 SHA-256.
- `src/proofindexcert/` — Python IR, canonicalizer, `Smtlink 3` compiler, `FormalWeaver` DAG verifier, read-only Channel-1 adapter, Lean emitter, ctypes bridge, 3-way verifier, drop-in shim & CLI.
- `bench/run_all_cohorts.py` & `artifacts/{golden_vectors.json,phase1_report.json}` — reproducible 3-cohort benchmark runner and verified receipts.

---

## Licensing, Attribution & Non-Affiliation Disclosure

- **Code:** MIT License ([LICENSE](LICENSE)) — Copyright (c) 2026 Jordan D. Endres.
- **Formal Proofs, Golden Vectors & Benchmark Artifacts:** CC0 1.0 Universal ([LICENSE-DATA-CC0](LICENSE-DATA-CC0)).
- **Author:** Jordan D. Endres (ORCID `0009-0007-1081-324X`). Assisted by Gemini 4 Neon xHigh with independent human review and machine-checked Lean 4 / Z3 / native verification.
- **Independent Research Disclaimer:** This repository is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.
