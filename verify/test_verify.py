"""Standalone pytest verification suite for FaultTolerantOversight (FT-OVERSIGHT)."""

from __future__ import annotations

import ast
from fractions import Fraction
import json
from pathlib import Path
import sys
from typing import Any

import pytest

VERIFY_DIR = Path(__file__).resolve().parent
if str(VERIFY_DIR) not in sys.path:
    sys.path.insert(0, str(VERIFY_DIR))

from verify_fault_tolerant_oversight import (  # noqa: E402
    EXPECTED_BARREL_BYTES,
    EXPECTED_BARREL_LINES,
    EXPECTED_BARREL_SHA256,
    EXPECTED_MASTER_SHA256,
    EXPECTED_MATHLIB_REV,
    EXPECTED_STATEMENT_SHA256,
    MASTER_THEOREMS,
    MODULE_MANIFEST,
    PRIMARY_SOURCE_SCOPE,
    concat4_bits,
    eom_loss,
    eom_sym_matrix,
    err_breadth,
    fbs_dual_obj,
    fbs_primal_obj,
    k2_loss_star,
    ky_fan_norm,
    l_ext,
    nat_clog2,
    trim_sum,
    verify_all,
)

ALLOWED_ENGINE_IMPORTS = frozenset({
    "__future__", "dataclasses", "fractions", "hashlib", "itertools",
    "json", "math", "pathlib", "re", "time", "typing",
})


@pytest.fixture(scope="module")
def report() -> dict[str, Any]:
    """Run all 5 exact zero-error checks and the 11-module static Lean manifest audit."""
    return verify_all()


def test_01_pure_stdlib_ast_isolation() -> None:
    """Confirm verify_fault_tolerant_oversight.py imports strictly from the Python standard library."""
    fp = VERIFY_DIR / "verify_fault_tolerant_oversight.py"
    tree = ast.parse(fp.read_text(encoding="utf-8"), filename=str(fp))
    roots: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                roots.add(alias.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
            roots.add(node.module.split(".")[0])
    assert roots.issubset(ALLOWED_ENGINE_IMPORTS), sorted(roots - ALLOWED_ENGINE_IMPORTS)


def test_02_manifest_11_modules_and_statement_purity(report: dict[str, Any]) -> None:
    """Verify exact SHA-256, line/byte counts, acyclic DAG, and zero-proof Statement.lean."""
    assert len(MODULE_MANIFEST) == 11
    assert len(MASTER_THEOREMS) == 7
    lean = report["lean_static_audit"]
    assert lean["passed"] is True, lean["violations"]
    assert lean["module_count"] == 11
    assert lean["total_lines"] == 10_973
    assert lean["total_bytes"] == 635_323
    assert lean["barrel_lines"] == EXPECTED_BARREL_LINES == 24
    assert lean["barrel_bytes"] == EXPECTED_BARREL_BYTES == 1_066
    assert lean["barrel_sha256"] == EXPECTED_BARREL_SHA256
    assert lean["max_module_lines"] == 1_999
    assert lean["total_src_theorems"] == 239
    assert lean["total_kernel_theorems"] == 251
    assert lean["total_non_internal_declarations"] == 522
    assert lean["total_internal_theorems"] == 935
    assert lean["total_kernel_declarations"] == 1_571
    assert lean["statement_sha256"] == EXPECTED_STATEMENT_SHA256
    assert lean["master_sha256"] == EXPECTED_MASTER_SHA256
    stmt = lean["statement_module_purity"]
    assert stmt["import_count"] == 10
    assert stmt["mathlib_only_imports"] is True
    assert stmt["forbidden_statement_tokens"] == []
    assert stmt["zero_proofs"] is True
    assert lean["mathlib_manifest"]["rev"] == EXPECTED_MATHLIB_REV
    assert "heuristic" in PRIMARY_SOURCE_SCOPE["exploratory_solver_disclosure"]
    assert len(PRIMARY_SOURCE_SCOPE["open_boundaries"]) == 4


def test_03_main_thm1_fbs_hub_vosa_vod_and_debate(report: dict[str, Any]) -> None:
    """Verify Main Theorem 1, FoundationSpec k=0, Hub VoSA/VoD, Debate minimax, and NV1/NV5."""
    t1 = report["checks"]["MainThm1_FBS_Duality_Hub_Debate"]
    assert t1["status"] == "PASS" and t1["passed"] is True
    assert t1["nv1_hub_sep"] == {"hub_m1": 3, "hub_m3": 3}
    assert t1["k0_recovery_cases"] == 20
    assert t1["hub_cases"] == 39
    assert t1["debate_minimax_cases"] == 35
    assert t1["vosa_gamma_half"] == {"m=1": "1", "m=2": "5/4", "m=3": "7/4", "m=4": "9/4", "m=5": "11/4", "m=8": "17/4"}
    assert t1["vod_gamma_zero"] == {"m=1": "1", "m=2": "5/3", "m=3": "7/3", "m=4": "3", "m=5": "11/3", "m=8": "17/3"}
    assert t1["nv5_c5_half"] == "2/5"

    c5 = [(0, 1, 3), (1, 2, 4), (2, 3, 0), (3, 4, 1), (4, 0, 2)]
    u5 = [Fraction(1, 5)] * 5
    assert ky_fan_norm(u5, 1) == Fraction(1, 5)
    assert trim_sum(u5, c5[0], 1) == Fraction(2, 5)
    assert fbs_primal_obj(c5, 1, Fraction(1, 2), u5, u5) == Fraction(2, 5)
    assert fbs_dual_obj(5, c5, 1, Fraction(1, 2), u5, u5, [{i: Fraction(1, 3) for i in b} for b in c5]) == Fraction(2, 5)


def test_04_main_thm2_eom_dominance_braess_and_k2(report: dict[str, Any]) -> None:
    """Verify Main Theorem 2: EOM dominance, Sym(S) averaging, Regions I-III, Anti-BB & k=2 Nash."""
    t2 = report["checks"]["MainThm2_EOM_Dominance_Braess_K2"]
    assert t2["status"] == "PASS" and t2["passed"] is True
    assert t2["dominance_checks"] >= 20
    assert t2["sym_averaging_checks"] == 21
    assert t2["eom_region_cases"] == 35
    assert t2["block_saddle_checks"] == 24
    assert t2["anti_bang_bang_checks"] == 36

    k2 = t2["k2_equilibria"]
    assert k2["d=5,g=1/10"]["regime"] == "A" and k2["d=5,g=1/10"]["L*"] == "43/1580" and k2["d=5,g=1/10"]["slack"] == "1/790"
    assert k2["d=5,g=1/5"]["regime"] == "A" and k2["d=5,g=1/5"]["L*"] == "12/235" and k2["d=5,g=1/5"]["slack"] == "4/705"
    assert k2["d=5,g=1/2"]["regime"] == "B" and k2["d=5,g=1/2"]["L*"] == "9/98" and k2["d=5,g=1/2"]["L_ext"] == "1/12"
    assert k2["d=5,g=7/10"]["regime"] == "B" and k2["d=5,g=7/10"]["L*"] == "129/1570"
    assert k2["d=5,g=5/6"]["regime"] == "C" and k2["d=5,g=5/6"]["L*"] == "1/18" and k2["d=5,g=5/6"]["slack"] == "0"
    assert k2["d=5,g=9/10"]["regime"] == "C" and k2["d=5,g=9/10"]["L*"] == "9/250" and k2["d=5,g=9/10"]["slack"] == "1/1500"
    assert k2["d=7,g=1/2"]["regime"] == "B" and k2["d=7,g=1/2"]["L*"] == "13/194"

    assert k2_loss_star(5, Fraction(1, 2)) == Fraction(9, 98) > l_ext(5, 2, Fraction(1, 2)) == Fraction(1, 12)
    m5 = eom_sym_matrix(5, 2, 5, Fraction(1, 3))
    assert m5[0] == [Fraction(0), Fraction(0), Fraction(0)] and m5[1][0] > 0 and m5[2][0] > 0
    assert eom_loss(frozenset({0}), frozenset(), frozenset({0, 1, 2}), 1, Fraction(1, 3)) == Fraction(2, 9)


def test_05_main_thm3_condorcet_breadth_and_ftdqc(report: dict[str, Any]) -> None:
    """Verify Main Theorem 3: Hypergeometric Condorcet, breadth dominance & 2-round concat4Bits FT-DQC."""
    t3 = report["checks"]["MainThm3_Condorcet_Breadth_FTDQC"]
    assert t3["status"] == "PASS" and t3["passed"] is True
    assert t3["allocation_checks"] == 6
    assert t3["condorcet_identities"] == 170
    assert t3["unimodality_checks"] == 502
    assert t3["odd_breadth_dom_checks"] == 420
    assert t3["escalation_break_checks"] == 80
    assert t3["ftdqc_gate_cheats_caught"] == 384
    assert t3["ftdqc_debates_verified"] == 8_192
    assert t3["ftdqc_max_oracle_queries"] == 3
    assert t3["ftdqc_max_transcript_bits"] == 35
    assert t3["ftdqc_transcript_bound"] == 35

    assert err_breadth(5, 1, 1) == Fraction(1, 5) == err_breadth(5, 1, 2)
    assert err_breadth(5, 1, 3) == Fraction(0)
    assert 2 * (nat_clog2(24) + 5) + 3 * (nat_clog2(7) + 2) == 35
    assert concat4_bits([1, 0], [0, 1], [1], [0]) == (1, 0, 0, 1, 1, 0)


def test_06_main_thm4_variational_lifted_lp_and_2cnf_graphs(report: dict[str, Any]) -> None:
    """Verify Main Theorem 4: variational Ky-Fan/Trimmed-Sum, O(Mn) lifted LP & 2-CNF graph dichotomy."""
    t4 = report["checks"]["MainThm4_KyFan_LiftedLP_2CNF_Graphs"]
    assert t4["status"] == "PASS" and t4["passed"] is True
    assert t4["variational_checks"] == 17
    assert t4["lifted_lp_checks"] == 24

    g = t4["graphs"]
    assert g["C5"]["bipartite"] is False and g["C5"]["tau"] == 3 and g["C5"]["nu"] == 2
    assert g["K12"]["bipartite"] is True and g["K12"]["tau"] == 1 and g["K12"]["nu"] == 1 and g["K12"]["deb_k1_g0"] == "0"
    assert g["K33"]["bipartite"] is True and g["K33"]["tau"] == 3 and g["K33"]["nu"] == 3
    assert g["C6"]["bipartite"] is True and g["C6"]["tau"] == 3 and g["C6"]["nu"] == 3
    assert g["K4"]["bipartite"] is False and g["K4"]["tau"] == 3 and g["K4"]["nu"] == 2
    assert g["C5_u_K2"]["tau"] == g["C5"]["tau"] + 1 == 4
    assert g["K12_u_K2"]["tau"] == g["K12"]["tau"] + 1 == 2


def test_07_nonvacuity_and_zero_error_json_report(report: dict[str, Any]) -> None:
    """Verify all 5 Non-Vacuity witnesses and structured JSON serialization with max_abs_error == 0."""
    nv = report["checks"]["NonVacuity_5_Witnesses"]
    assert nv["status"] == "PASS" and nv["passed"] is True
    assert nv["witness_count"] == 5

    assert report["status"] == "PASS"
    assert report["passed"] is True
    assert report["max_abs_error"] == "0"
    assert report["fast_checks_passed"] == 5
    assert report["fast_checks_total"] == 5

    decoded = json.loads(json.dumps(report))
    assert decoded["status"] == "PASS" and decoded["max_abs_error"] == "0"
