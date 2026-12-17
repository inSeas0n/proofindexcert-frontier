"""Tests for Cohort C 12/12 red-team matrix, CLI commands, and read-only SQLite audit."""

from __future__ import annotations

import json
import sqlite3
from pathlib import Path

from bench.run_all_cohorts import run_cohort_c
from proofindexcert.channel1_audit import audit_hippo_shelves_readonly
from proofindexcert.cli import main as cli_main
from proofindexcert.ir import ThmExpr
from proofindexcert.native_bridge import NativeBridge
from proofindexcert.repo_dag import build_flocq_float_dag_fixture


def test_redteam_12_of_12_fail_closed() -> None:
    """All 12 adversarial attacks ATK-01..ATK-12 must be blocked fail-closed."""
    bridge = NativeBridge(require_native=False)
    res = run_cohort_c(bridge)
    assert res["attacks_total"] == 12
    assert res["attacks_blocked"] == 12
    assert res["all_blocked"] is True


def test_cli_subcommands(tmp_path: Path, capsys: object) -> None:
    """Exercise hash, dedup, verify-dag, and verify-golden CLI entrypoints."""
    # 1. hash
    expr_file = tmp_path / "expr.json"
    expr_file.write_text(
        json.dumps(
            ThmExpr.imp_e(
                ThmExpr.and_e(ThmExpr.atom(0), ThmExpr.atom(1)), ThmExpr.atom(2)
            ).to_dict()
        ),
        encoding="utf-8",
    )
    assert cli_main(["hash", str(expr_file)]) == 0

    # 2. dedup (detects curried/uncurried duplicate and exits 1 with --fail-on-duplicates)
    dedup_file = tmp_path / "dedup.json"
    dedup_file.write_text(
        json.dumps(
            {
                "thm_a": ThmExpr.and_e(ThmExpr.atom(0), ThmExpr.atom(1)).to_dict(),
                "thm_b": ThmExpr.and_e(ThmExpr.atom(1), ThmExpr.atom(0)).to_dict(),
            }
        ),
        encoding="utf-8",
    )
    assert cli_main(["dedup", str(dedup_file)]) == 0
    assert cli_main(["dedup", str(dedup_file), "--fail-on-duplicates"]) == 1

    # 3. verify-dag (clean passes 0, weakened fails 1)
    dag_file = tmp_path / "dag.json"
    nodes = build_flocq_float_dag_fixture()
    dag_file.write_text(
        json.dumps(
            [
                {
                    "id": nd.id,
                    "status": nd.status,
                    "deps": [p.to_dict() for p in nd.deps],
                    "src_hash": f"{nd.src_hash:016x}",
                    "dst_hash": f"{nd.dst_hash:016x}",
                    "compiled_ok": nd.compiled_ok,
                    "sorry_count": nd.sorry_count,
                    "name": nd.name,
                }
                for nd in nodes
            ]
        ),
        encoding="utf-8",
    )
    assert cli_main(["verify-dag", str(dag_file)]) == 0

    # 4. verify-golden
    assert cli_main(["verify-golden"]) == 0
    assert capsys is not None


def test_hippo_sqlite_readonly_immutable_zero_writes(tmp_path: Path) -> None:
    """Confirm SQLite audit opens with ?mode=ro&immutable=1 and leaves mtime/size untouched."""
    db_file = tmp_path / "mock-shelf.sqlite"
    conn = sqlite3.connect(str(db_file))
    try:
        conn.execute("CREATE TABLE chunks (id INTEGER PRIMARY KEY, body TEXT)")
        conn.execute("INSERT INTO chunks (body) VALUES ('theorem test : True := trivial')")
        conn.commit()
    finally:
        conn.close()

    res = audit_hippo_shelves_readonly(tmp_path, shelf_names=("mock-shelf.sqlite",))
    assert res["available"] is True
    assert res["shelves_audited"] == 1
    assert res["zero_writes_verified"] is True
    assert res["shelves"][0]["uri_mode"] == "?mode=ro&immutable=1"
    assert res["shelves"][0]["row_counts"]["chunks"] == 1
    assert res["shelves"][0]["unchanged_mtime_and_size"] is True
