<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="ProofIndexCert v1.0.0: Proof-Carrying Theorem Equivalence Hashing, Smtlink-3 Lowering and Repo DAG Alignment" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<p align="center">
  <a href="lean/VerifyAxioms.lean"><img src="https://img.shields.io/badge/Lean_4.37.0-83_Theorems_%C2%B7_0_Mathlib-1a73e8?style=flat-square" alt="Lean 4.37.0"></a>
  <a href="formalization.yaml"><img src="https://img.shields.io/badge/Kernels-5%2F5_Paranoid_%2B_Palomar-188038?style=flat-square" alt="5-Kernel Audit"></a>
  <a href="https://doi.org/10.5281/zenodo.25326209"><img src="https://zenodo.org/badge/DOI/10.5281/zenodo.25326209.svg" alt="DOI 10.5281/zenodo.25326209"></a>
  <a href="https://github.com/inSeas0n/proofindexcert-frontier/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/inSeas0n/proofindexcert-frontier/ci.yml?branch=main&style=flat-square&label=CI" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-MIT_%2F_CC0--1.0_%2F_CC--BY--4.0-5f6368?style=flat-square" alt="Licenses"></a>
  <a href="llms.txt"><img src="https://img.shields.io/badge/Agents-llms.txt-7472fe?style=flat-square" alt="Agent Index"></a>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`dred-egglog`](https://github.com/inSeas0n/dred-egglog) · [`MathAbstract`](https://github.com/inSeas0n/MathAbstract) · [`eqabscert-frontier`](https://github.com/inSeas0n/eqabscert-frontier) · [`datalog-guard-frontier`](https://github.com/inSeas0n/datalog-guard-frontier) · [Agent Index](llms.txt) · [All Repos](https://github.com/inSeas0n/inSeas0n/blob/main/docs/CATALOG.md)
<!-- fleet:constellation:end -->

# ProofIndexCert (`v1.0.0`): Proof-Carrying Theorem Hashing, SMT-LIB Lowering & Repo DAG Alignment

**Author:** Jordan D. Endres (`Independent Researcher`, ORCID [0009-0007-1081-324X](https://orcid.org/0009-0007-1081-324X), [jordanendres.com](https://jordanendres.com)) · **Preprint:** [Preprint PDF (`v1.0.0`)](https://github.com/inSeas0n/proofindexcert-frontier/releases/download/v1.0.0/proofindexcert-frontier-v1.0.0.pdf) ([LaTeX Source](paper/main.tex), [CC-BY-4.0](LICENSE-DOCS-CC-BY-4.0)) · **DOI:** [`10.5281/zenodo.25326209`](https://doi.org/10.5281/zenodo.25326209) (Concept [`10.5281/zenodo.25326208`](https://doi.org/10.5281/zenodo.25326208))

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Gemini or Google products denote third-party tools used or evaluated, and all trademarks belong to their respective owners.

## Four Formal Soundness Laws (`PI1`–`PI4`, Strictly `0 B` GPU)

`ProofIndexCert v1.0.0` unifies four formal-ecosystem soundness laws across Pure-`Init` Lean `4.37.0`, fail-closed Z3 `5.5.0`, and zero-dep zero-FMA `C++20/AVX-512` with 3-way bit-exact parity (`0` mismatches):

1. **`PI1` Modulo-Rewrite & Binder Hashing (arXiv:2611.29603):** De Bruijn α-normalization, currying, `x ∉ FV(B)`-guarded binder swaps, and `And`/`Or`/`Eq`/`Add` hashing; blocks dependent swaps (`BUG1a`) and `Imp`/`Sub`/`Div` merges (`BUG1b`).
2. **`PI2` `Smtlink 3` Typed Lowering (arXiv:2612.05749):** Typed `Nat`/`UInt32`/`Int`/`Bool` SMT-LIB lowering discharging `a >= b`, `x + y < 2^32`, and `y != 0`; blocks truncation (`BUG2a`), wraparound (`BUG2b`), and `div 0` (`BUG2c`).
3. **`PI3` `FormalWeaver` Repo DAG Alignment (arXiv:2611.40218):** Topological acyclicity, frozen-upstream Merkle pins, and `PI1` spec-hash alignment; blocks `0`-sorry spec weakening (`BUG3a`) and upstream hash drift (`BUG3b`).
4. **`PI4` Mandatory `SAT(H)` Anti-Vacuity (arXiv:2610.08144):** Requires an explicit `SAT(H)` witness before accepting `UNSAT(H /\ ~phi)`; blocks contradictory-hypothesis vacuous proofs (`BUG4`: `x > 5 /\ x < 3`).

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/bench-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/bench-light.svg">
    <img alt="ProofIndexCert v1.0.0 Sealed Zen 5 AVX-512F and Channel-1 Benchmarks" src="assets/bench-light.svg" width="100%">
  </picture>
</p>

## Verified Release Metrics (`v1.0.0`, `0 B` GPU)

| Gate | Verified Outcome | Source |
| :--- | :--- | :--- |
| **Lean `4.37.0` Tower** | **83 pos. thms** (`63` public / `6` modules; `26` `#guard_msgs`; `0` Mathlib/`sorryAx`/`native_decide`/`grind`) | [VerifyAxioms.lean](lean/VerifyAxioms.lean) |
| **5-Kernel + Palomar** | **5/5 kernels** (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`), `palomar_ready=true` | [formalization.yaml](formalization.yaml) |
| **Neg & Z3 Suite** | **10/10** failing `lean/neg/` (`rc=1`) · **16/16** Z3 `5.5.0` (`0` `z3.unknown`, `BUG1a`–`BUG4`) | [verify_proofindexcert_z3.py](proofs/symbolic/verify_proofindexcert_z3.py) |
| **3-Way Parity** | **100% bit-exact** (`15/15` pairs + `4/4` DAG nodes, `0` drift, SHA-256 `18841caa1c9d...`) | [golden_vectors.json](artifacts/golden_vectors.json) |
| **Cohort A Suites** | **24/24** suites (`7` syntactic misses recovered via canonicalization, `0` false-positive merges) | [phase1_report.json](artifacts/phase1_report.json) |
| **200k Merkle Hash** | **`3.45 ms`** Zen 5 AVX-512F (**`57.97 M`/s**, **`478.23 M` nodes/s**, **`1,110.93x`** Py, **`1.894x`** Scalar CI `[1.580, 2.241]`) | [proofindexcert_avx512.cpp](csrc/proofindexcert_avx512.cpp) |
| **200k Dedup & DAG** | Dedup **`3.714 ms`** (`132.44x` Py, `152,332` unique / `39,472` clusters); `2,048`-node DAG **`5.848 ms`** (`6.6x` Py) | [phase1_report.json](artifacts/phase1_report.json) |
| **Channel-1 Audit** | Read-only (`0` writes): `12` repos (`1,160` thms, `27` clusters), `72` `mathlib4` (`1,892` thms, `44` clusters), `4` Hippo shelves | [channel1_audit.py](src/proofindexcert/channel1_audit.py) |
| **Red-Team & Suite** | **12/12** attacks (`ATK-01..12`) blocked fail-closed · `14/14` `pytest`, `0` `ruff`/`ty` | [run_all_cohorts.py](bench/run_all_cohorts.py) |

## Quickstart & Sequential Verification (`0 B` GPU, `concurrency = 1`)

```bash
export CUDA_VISIBLE_DEVICES=-1
sha256sum -c SHA256SUMS.txt
lake -d lean build
(cd lean && lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean)
(cd lean && lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean)
uv sync --extra dev
uv run --no-sync python proofs/symbolic/verify_proofindexcert_z3.py
uv run --no-sync proofindexcert verify-golden --require-native
uv run --no-sync pytest -v && uv run --no-sync ruff check && uv run --no-sync ty check
```

## Licensing & AI Assistance

- **AI Assistance:** Assisted by **Gemini 4 Neon xHigh**; all theorems, golden vectors, native kernels, and audit receipts are independently machine-checked via Lean `4.37.0`, 5 proof kernels, Z3, and `pytest`.
- **Hybrid Licensing:** Code under **[MIT](LICENSE)**; Lean proofs, golden vectors, and audit artifacts under **[CC0-1.0](LICENSE-DATA-CC0)**; technical report and figures (`paper/`) under **[CC-BY-4.0](LICENSE-DOCS-CC-BY-4.0)**. Manifest: [SHA256SUMS.txt](SHA256SUMS.txt) · Metadata: [CITATION.cff](CITATION.cff), [codemeta.json](codemeta.json).
