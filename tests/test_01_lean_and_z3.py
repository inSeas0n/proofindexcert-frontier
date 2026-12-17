"""Sequential Lean 4.37.0 proof-tower, negative-control, and Z3 symbolic tests."""

from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = REPO_ROOT / "lean"
NEG_DIR = LEAN_DIR / "neg"


def _clean_env() -> dict[str, str]:
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["PYTHONUTF8"] = "1"
    return env


def test_lean_verify_axioms_clean() -> None:
    """Verify VerifyAxioms.lean reports >= 42 theorems and zero forbidden axioms."""
    proc = subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            "VerifyAxioms.lean",
        ],
        cwd=LEAN_DIR,
        env=_clean_env(),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, f"VerifyAxioms failed:\n{proc.stdout}\n{proc.stderr}"
    out = proc.stdout + proc.stderr
    for forbidden in ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler", "Mathlib"):
        assert forbidden not in out, f"Forbidden token {forbidden!r} in VerifyAxioms output"

    audited_lines = [
        ln for ln in out.splitlines() if ln.startswith("'ProofIndexCert.") and "depend" in ln
    ]
    assert len(audited_lines) >= 42, f"Expected >= 42 audited theorems, got {len(audited_lines)}"

    # Constructive core modules must never depend on Classical.choice
    for ln in audited_lines:
        if any(
            mod in ln
            for mod in (
                "ProofIndexCert.SmtRewriteLower.",
                "ProofIndexCert.RepoDAGAlignment.",
                "ProofIndexCert.AntiVacuityGuard.",
            )
        ):
            assert "Classical.choice" not in ln, f"Constructive core leaked Classical.choice: {ln}"


def test_lean_ten_negative_controls_fail_kernel_elaboration() -> None:
    """All 10 lean/neg/neg_*.lean files MUST fail genuine Lean kernel elaboration (rc = 1)."""
    neg_files = sorted(NEG_DIR.glob("neg_*.lean"))
    assert len(neg_files) == 10, f"Expected 10 negative controls, found {len(neg_files)}"

    for nf in neg_files:
        proc = subprocess.run(
            [
                "lake",
                "env",
                "lean",
                "-D",
                "warningAsError=true",
                "-D",
                "warn.sorry=true",
                str(nf),
            ],
            cwd=LEAN_DIR,
            env=_clean_env(),
            capture_output=True,
            text=True,
            check=False,
        )
        assert proc.returncode != 0, f"Negative control {nf.name} unexpectedly passed!"
        combined = proc.stdout + proc.stderr
        assert "unknown module prefix" not in combined, (
            f"Negative control {nf.name} failed on missing import instead of kernel proof"
        )
        assert "expected token" not in combined, (
            f"Negative control {nf.name} failed on syntax error instead of kernel proof"
        )


def test_z3_symbolic_proof_suite_passes() -> None:
    """Run proofs/symbolic/verify_proofindexcert_z3.py and confirm 100% pass, 0 unknown accepts."""
    script = REPO_ROOT / "proofs" / "symbolic" / "verify_proofindexcert_z3.py"
    proc = subprocess.run(
        [sys.executable, str(script)],
        cwd=REPO_ROOT,
        env=_clean_env(),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, f"Z3 suite failed:\n{proc.stdout}\n{proc.stderr}"
    payload = json.loads(proc.stdout)
    assert payload["all_passed"] is True
    assert payload["unknown_accepts"] == 0
    assert payload["passed_checks"] == payload["total_checks"] >= 16
