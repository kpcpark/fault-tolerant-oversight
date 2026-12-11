"""Standalone pure-stdlib exact verification engine for FaultTolerantOversight (FT-OVERSIGHT).

Uses 100% Python 3.10+ standard library only (zero third-party runtime dependencies).
All minimax, Farkas LP, sycophancy game, Hypergeometric Condorcet, 2-round FT-DQC circuit,
and monotone 2-CNF graph checks use exact `fractions.Fraction` and arbitrary-precision integer
arithmetic (`max_abs_error == "0"`).

Exploratory-solver disclosure: during preliminary hypothesis discovery (not shipped as proof
evidence), exact rational LP and symbolic algebra helpers were used solely as heuristic search
prior to exact rational verification. Every theorem in the manuscript is formally proved in the
Lean 4.36.0 kernel (11 acyclic modules, zero `sorry`, standard axioms only), and every check in
this script uses pure Python stdlib exact arithmetic.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path
import re
import time
from typing import Any, Sequence

VERIFY_DIR: Path = Path(__file__).resolve().parent
REPO_ROOT: Path = VERIFY_DIR.parent

EXPECTED_MATHLIB_REV: str = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
EXPECTED_TOOLCHAIN: str = "leanprover/lean4:v4.36.0"
EXPECTED_PACKAGE_NAME: str = "fault_tolerant_oversight"
EXPECTED_BARREL_REL: str = "FaultTolerantOversight.lean"
EXPECTED_BARREL_LINES: int = 24
EXPECTED_BARREL_BYTES: int = 1066
EXPECTED_BARREL_SHA256: str = (
    "467f9927245f7d6fa96f923e6fb96d94b89515b9c5f47f56c337b1f102c8e66c"
)
EXPECTED_STATEMENT_SHA256: str = (
    "d62f30c192761d27a42d1c17f69459ca18a2819019eb948147b39615675dd23f"
)
EXPECTED_MASTER_SHA256: str = (
    "3a6a8d100f08060f71a011d97334f5ad23940ee6c168bf8ba74d34c5d110a593"
)

MASTER_THEOREMS: tuple[str, ...] = (
    "FaultTolerantOversight.foundationSpec",
    "FaultTolerantOversight.mainTheorem1Spec",
    "FaultTolerantOversight.mainTheorem2Spec",
    "FaultTolerantOversight.mainTheorem3Spec",
    "FaultTolerantOversight.mainTheorem4Spec",
    "FaultTolerantOversight.nonVacuitySpec",
    "FaultTolerantOversight.faultTolerantOversightMasterSpec",
)

FORBIDDEN_LEAN_KEYWORDS: tuple[str, ...] = (
    "sorry",
    "admit",
    "axiom",
    "native_decide",
    "unsafe",
    "implemented_by",
    "csimp",
    "partial",
    "maxHeartbeats",
)

STATEMENT_FORBIDDEN_TOKENS: tuple[str, ...] = (
    "theorem",
    "lemma",
    "example",
    "by",
    *FORBIDDEN_LEAN_KEYWORDS,
    "elab",
    "elab_rules",
    "macro",
    "macro_rules",
    "syntax",
)

_Z, _ONE = Fraction(0), Fraction(1)


@dataclass(frozen=True)
class ModuleSpec:
    filename: str
    lines: int
    bytes_len: int
    src_thms: int
    kernel_thms: int
    non_internal_decls: int
    internal_thms: int
    total_decls: int
    sha256: str
    mathlib_imps: int
    local_imps: tuple[str, ...]

    @property
    def module(self) -> str:
        return f"FaultTolerantOversight.{self.filename.removesuffix('.lean')}"

    @property
    def rel_path(self) -> str:
        return f"FaultTolerantOversight/{self.filename}"


MODULE_MANIFEST: tuple[ModuleSpec, ...] = (
    ModuleSpec(
        "Statement.lean", 649, 44_821, 0, 0, 196, 27, 286,
        EXPECTED_STATEMENT_SHA256, 10, (),
    ),
    ModuleSpec(
        "KyFanLP.lean", 1_425, 84_091, 25, 26, 27, 71, 103,
        "c6abeb91e068136af3b638d8929bb3eef719df4e83db1147d573410622555da0", 4,
        ("FaultTolerantOversight.Statement",),
    ),
    ModuleSpec(
        "MinimaxCore.lean", 905, 52_073, 20, 20, 26, 33, 61,
        "d57f72dc3c1bda4cdb7309effb3b130f62c96585c54358eba9670ea942f4c4de", 3,
        ("FaultTolerantOversight.Statement", "FaultTolerantOversight.KyFanLP"),
    ),
    ModuleSpec(
        "HubSeparation.lean", 1_067, 58_108, 27, 27, 32, 63, 97,
        "bd0e82a4f7d321fd4c32521d3998d2325b2d961843d9331c02c9a2d579e4e3bd", 1,
        ("FaultTolerantOversight.Statement", "FaultTolerantOversight.KyFanLP", "FaultTolerantOversight.MinimaxCore"),
    ),
    ModuleSpec(
        "SycophancyPhase.lean", 1_999, 118_931, 42, 42, 46, 155, 210,
        "704242bc5453c52d17b8302355aff9e8c4c535827c608c7fff7171281167a1ca", 2,
        ("FaultTolerantOversight.Statement", "FaultTolerantOversight.MinimaxCore"),
    ),
    ModuleSpec(
        "SycophancyK2.lean", 529, 29_788, 9, 9, 10, 22, 33,
        "21ae60980f38e702713910a0b5020167c73512b5aeb37e8cbad7ea0cb9cda35a", 1,
        ("FaultTolerantOversight.Statement", "FaultTolerantOversight.SycophancyPhase"),
    ),
    ModuleSpec(
        "CondorcetBreadth.lean", 1_992, 116_146, 42, 42, 50, 274, 333,
        "7474f3a0c008d274965f399cc206a3cdb20bf88d72d015ec0a142b42f7fa33c0", 2,
        ("FaultTolerantOversight.Statement", "FaultTolerantOversight.MinimaxCore"),
    ),
    ModuleSpec(
        "FTDQC.lean", 1_209, 67_819, 37, 48, 86, 195, 300,
        "730136a9056339c39a0fa75189bc3d54410d917dbb51562e83df7786d8038bec", 1,
        ("FaultTolerantOversight.Statement", "FaultTolerantOversight.MinimaxCore"),
    ),
    ModuleSpec(
        "GraphComplexity.lean", 611, 32_005, 17, 17, 18, 22, 41,
        "82d588abc0ca080b5d060a9bf87d0ed86575c11e650618fb72daba63024767ee", 2,
        ("FaultTolerantOversight.Statement", "FaultTolerantOversight.MinimaxCore"),
    ),
    ModuleSpec(
        "NonVacuity.lean", 457, 24_511, 13, 13, 24, 73, 100,
        "e7a7c6dc959fa69f53f399b1cad937e4a4fc0e5b7dcbf7117138175e61cf82ad", 1,
        (
            "FaultTolerantOversight.Statement",
            "FaultTolerantOversight.KyFanLP",
            "FaultTolerantOversight.MinimaxCore",
            "FaultTolerantOversight.HubSeparation",
            "FaultTolerantOversight.SycophancyPhase",
            "FaultTolerantOversight.SycophancyK2",
            "FaultTolerantOversight.CondorcetBreadth",
            "FaultTolerantOversight.FTDQC",
            "FaultTolerantOversight.GraphComplexity",
        ),
    ),
    ModuleSpec(
        "Master.lean", 130, 7_030, 7, 7, 7, 0, 7,
        EXPECTED_MASTER_SHA256, 0,
        (
            "FaultTolerantOversight.Statement",
            "FaultTolerantOversight.KyFanLP",
            "FaultTolerantOversight.MinimaxCore",
            "FaultTolerantOversight.HubSeparation",
            "FaultTolerantOversight.SycophancyPhase",
            "FaultTolerantOversight.SycophancyK2",
            "FaultTolerantOversight.CondorcetBreadth",
            "FaultTolerantOversight.FTDQC",
            "FaultTolerantOversight.GraphComplexity",
            "FaultTolerantOversight.NonVacuity",
        ),
    ),
)

PRIMARY_SOURCE_SCOPE: dict[str, Any] = {
    "title": (
        "Fault-Tolerant Scalable Oversight: Exact Minimax Thresholds, Sycophancy Phase Transitions, "
        "and Complexity Boundaries in Prover-Verifier and Debate Games"
    ),
    "anchors": ("arXiv:2311.14125v1", "arXiv:2602.08630v1", "arXiv:2610.02557v1"),
    "exploratory_solver_disclosure": (
        "Preliminary hypothesis discovery used exact rational LP and symbolic algebra utilities "
        "solely as heuristic candidate search prior to exact verification; every shipped check "
        "in verify/verify_fault_tolerant_oversight.py uses 100% Python stdlib exact arithmetic, "
        "and every theorem is formally verified in Lean 4.36.0."
    ),
    "open_boundaries": (
        "Closed-form piecewise-rational judge-aware equilibria for arbitrary k >= 3 and Stackelberg-optimal judge-aware verifier design beyond fixed EOM.",
        "Tight recursive depth-d tree composition of fbs_k under persistent blind spots across internal nodes.",
        "Computationally bounded provers with obfuscated traces under persistent blind spots.",
        "Continuous, correlated, or adaptive reward-model bias channels beyond persistent binary bit-flip blind spots |S| <= k.",
    ),
}


# --- Exact Rational Primitives ---
def ky_fan_norm(r: Sequence[Fraction], k: int) -> Fraction:
    return sum(sorted(r, reverse=True)[:k], _Z) if k > 0 else _Z


def trim_sum(r: Sequence[Fraction], block: Sequence[int], k: int) -> Fraction:
    return sum(sorted((r[i] for i in block), reverse=True)[k:], _Z)


def fbs_primal_obj(
    blocks: Sequence[Sequence[int]],
    k: int,
    gamma: Fraction,
    p: Sequence[Fraction],
    r: Sequence[Fraction],
) -> Fraction:
    assert all(x >= _Z for x in p) and sum(p, _Z) == _ONE
    assert len(r) == len(p) and all(_Z <= ri <= pi for pi, ri in zip(p, r))
    om = _ONE - gamma
    return min(gamma * sum((p[i] for i in b), _Z) + om * trim_sum(r, b, k) for b in blocks) - om * ky_fan_norm(r, k)


def fbs_dual_obj(
    n: int,
    blocks: Sequence[Sequence[int]],
    k: int,
    gamma: Fraction,
    mu: Sequence[Fraction],
    alpha: Sequence[Fraction],
    beta: Sequence[dict[int, Fraction]],
) -> Fraction:
    assert len(mu) == len(blocks) and all(m >= _Z for m in mu) and sum(mu, _Z) == _ONE
    assert len(alpha) == n and all(_Z <= a <= _ONE for a in alpha) and sum(alpha, _Z) <= k
    assert len(beta) == len(blocks)
    assert all(all(_Z <= bm[i] <= _ONE for i in b) and sum((bm[i] for i in b), _Z) <= k for b, bm in zip(blocks, beta))
    om = _ONE - gamma
    return max(
        gamma * sum((mu[j] for j, b in enumerate(blocks) if i in b), _Z)
        + om * max(_Z, sum((mu[j] * (_ONE - beta[j][i]) for j, b in enumerate(blocks) if i in b), _Z) - alpha[i])
        for i in range(n)
    )


def build_lifted_fbs_lp(
    n: int,
    blocks: Sequence[Sequence[int]],
    k: int,
    gamma: Fraction,
    force_r_eq_p: bool = False,
) -> tuple[list[tuple[int, int]], list[tuple[str, tuple[tuple[int, int], ...], int]], int, dict[str, int]]:
    gn, gd = gamma.numerator, gamma.denominator
    hn = gd - gn
    idx_t, idx_p, idx_r = 0, list(range(1, 1 + n)), list(range(1 + n, 1 + 2 * n))
    idx_tau, idx_s, cur = 1 + 2 * n, list(range(2 + 2 * n, 2 + 3 * n)), 2 + 3 * n
    rows: list[tuple[str, tuple[tuple[int, int], ...], int]] = [("eq", tuple((i, 1) for i in idx_p), 1)]
    rows.extend(("eq" if force_r_eq_p else "le", ((idx_r[i], 1), (idx_p[i], -1)), 0) for i in range(n))
    rows.extend(("le", ((idx_r[i], 1), (idx_tau, -1), (idx_s[i], -1)), 0) for i in range(n))
    for b in blocks:
        sj, cur, epi = cur, cur + 1, [(idx_t, gd)]
        for i in b:
            eji, cur = cur, cur + 1
            rows.extend((("le", ((eji, 1), (idx_r[i], -1)), 0), ("le", ((eji, 1), (sj, -1)), 0)))
            if gn:
                epi.append((idx_p[i], -gn))
            if hn:
                epi.append((eji, -hn))
        if hn * k:
            epi.append((sj, hn * k))
        rows.append(("le", tuple(epi), 0))
    obj = (
        [(idx_t, gd)]
        + ([(idx_tau, -hn * k)] if hn * k else [])
        + ([(idx_s[i], -hn) for i in range(n)] if hn else [])
    )
    return obj, rows, gd, {"num_vars": cur, "num_rows": len(rows), "sum_block_sizes": sum(len(b) for b in blocks)}


def verify_farkas_dual(
    obj: Sequence[tuple[int, int]],
    rows: Sequence[tuple[str, tuple[tuple[int, int], ...], int]],
    y: Sequence[Fraction],
) -> Fraction:
    assert len(y) == len(rows)
    aty: dict[int, Fraction] = {}
    for (kind, coeffs, _), yi in zip(rows, y):
        if kind == "le":
            assert yi >= _Z
        for var, coeff in coeffs:
            aty[var] = aty.get(var, _Z) + yi * coeff
    obj_map = dict(obj)
    assert all(aty.get(var, _Z) >= obj_map.get(var, 0) for var in set(aty) | set(obj_map))
    return sum((yi * rhs for (_, _, rhs), yi in zip(rows, y)), _Z)


def verify_lifted_fbs_feasible(
    n: int,
    blocks: Sequence[Sequence[int]],
    k: int,
    gamma: Fraction,
    t: Fraction,
    p: Sequence[Fraction],
    r: Sequence[Fraction],
    tau: Fraction,
    s: Sequence[Fraction],
    sigma: Sequence[Fraction],
    eta: Sequence[dict[int, Fraction]],
) -> Fraction:
    assert all(x >= _Z for x in p) and sum(p, _Z) == _ONE
    assert all(_Z <= ri <= pi for pi, ri in zip(p, r)) and tau >= _Z
    assert len(s) == n and all(si >= _Z and r[i] <= tau + si for i, si in enumerate(s))
    om = _ONE - gamma
    for b, sb, eb in zip(blocks, sigma, eta):
        assert sb >= _Z and all(_Z <= eb[i] <= r[i] and eb[i] <= sb for i in b)
        assert t <= gamma * sum((p[i] for i in b), _Z) + om * (sum((eb[i] for i in b), _Z) - k * sb)
    return t - om * (k * tau + sum(s, _Z))


def eom_config_loss(
    s_set: frozenset[int],
    a1: frozenset[int],
    b_set: frozenset[int],
    q_set: frozenset[int],
    g_set: frozenset[int],
) -> Fraction:
    a_only, b_only = a1 - b_set, b_set - a1
    if g_set:
        g0 = sum(1 for i in g_set if i in a_only)
        return _ONE if len(g_set) < 2 * g0 else (Fraction(1, 2) if 2 * g0 == len(g_set) else _Z)
    q0 = sum(1 for i in q_set if (i in b_only and i in s_set) or (i in a_only and i not in s_set))
    return _ONE if len(q_set) < 2 * q0 else (Fraction(1, 2) if 2 * q0 == len(q_set) else _Z)


def eom_loss(s_set: frozenset[int], a1: frozenset[int], b_set: frozenset[int], q: int, gamma: Fraction) -> Fraction:
    d_set = a1 ^ b_set
    q_eff, om, acc = min(q, len(d_set)), _ONE - gamma, _Z
    for q_tup in itertools.combinations(sorted(d_set), q_eff):
        q_set = frozenset(q_tup)
        for g_sz in range(q_eff + 1):
            wt = (gamma ** g_sz) * (om ** (q_eff - g_sz))
            if wt:
                acc += wt * sum(
                    (eom_config_loss(s_set, a1, b_set, q_set, frozenset(gt)) for gt in itertools.combinations(q_tup, g_sz)),
                    _Z,
                )
    return acc / math.comb(len(d_set), q_eff)


def eom_cell_loss(a: int, b: int, c: int, q: int, gamma: Fraction) -> Fraction:
    om, q_eff = _ONE - gamma, min(q, a + b + c)
    tot_c, acc = math.comb(a + b + c, q_eff), _Z
    for qb in range(min(q_eff, b) + 1):
        for qc in range(min(q_eff - qb, c) + 1):
            qa = q_eff - qb - qc
            if qa > a:
                continue
            loss_q = (om ** q_eff) * (_ONE if qb > qa + qc else (Fraction(1, 2) if qb == qa + qc else _Z))
            if gamma and qc:
                qab = qa + qb
                loss_q += sum(
                    (
                        math.comb(qc, gc)
                        * (gamma ** gc)
                        * (om ** (qc - gc))
                        * sum(
                            (
                                math.comb(qab, gab)
                                * (gamma ** gab)
                                * (om ** (qab - gab))
                                * (_ONE if gc > gab else Fraction(1, 2))
                                for gab in range(min(qab, gc) + 1)
                            ),
                            _Z,
                        )
                        for gc in range(1, qc + 1)
                    ),
                    _Z,
                )
            acc += Fraction(math.comb(a, qa) * math.comb(b, qb) * math.comb(c, qc), tot_c) * loss_q
    return acc


def eom_sym_matrix(d: int, k: int, q: int, gamma: Fraction) -> list[list[Fraction]]:
    return [
        [
            sum(
                (
                    Fraction(math.comb(t, r) * math.comb(k - t, j - r), math.comb(k, j))
                    * eom_cell_loss(d - t, t - r, j - r, q, gamma)
                    for r in range(max(0, j + t - k), min(j, t) + 1)
                ),
                _Z,
            )
            for t in range(k + 1)
        ]
        for j in range(k + 1)
    ]


def l_ext(d: int, k: int, gamma: Fraction) -> Fraction:
    return gamma * (_ONE - gamma) * k / (gamma * d + (_ONE - gamma) * (d + k))


def k2_loss_star(d: int, gamma: Fraction) -> Fraction:
    df = Fraction(d)
    if gamma <= Fraction(1, d):
        return 2 * gamma * (df - (df + 2) * gamma) / (df * df + 2 * df - (6 * df + 4) * gamma)
    if gamma < Fraction(d, d + 1):
        return 2 * gamma * (_ONE - gamma) * (df - gamma) / (df * df + 2 * df - (5 * df + 2) * gamma + 2 * (df + 1) * gamma * gamma)
    return 2 * gamma * (_ONE - gamma) / df


def _solve_3x3_exact(mat: Sequence[Sequence[Fraction]], rhs: Sequence[Fraction]) -> list[Fraction]:
    aug = [list(row) + [bi] for row, bi in zip(mat, rhs)]
    for i in range(3):
        piv = next(r for r in range(i, 3) if aug[r][i] != _Z)
        aug[i], aug[piv] = aug[piv], aug[i]
        aug[i] = [x / aug[i][i] for x in aug[i]]
        for r in range(3):
            if r != i and aug[r][i] != _Z:
                aug[r] = [aug[r][c] - aug[r][i] * aug[i][c] for c in range(4)]
    return [aug[i][3] for i in range(3)]


def err_breadth(d: int, k: int, q: int) -> Fraction:
    tot = math.comb(d, q)
    return sum(
        (
            Fraction(math.comb(k, x) * math.comb(d - k, q - x), tot)
            * (_ONE if 2 * x > q else (Fraction(1, 2) if 2 * x == q else _Z))
            for x in range(max(0, q - (d - k)), min(q, k) + 1)
        ),
        _Z,
    )


def nat_clog2(n: int) -> int:
    return 0 if n <= 1 else (n - 1).bit_length()


def concat4_bits(m1: Sequence[int], m0: Sequence[int], r1: Sequence[int], r0: Sequence[int]) -> tuple[int, ...]:
    return tuple(m1) + tuple(m0) + tuple(r1) + tuple(r0)


# --- Check 1: Main Theorem 1, FoundationSpec (k=0) & NV1/NV5 ---
def _hub_farkas_dual(m: int, gamma: Fraction, force_r_eq_p: bool) -> tuple[Fraction, list[Fraction]]:
    om, inv_m = _ONE - gamma, Fraction(1, m)
    if not force_r_eq_p or gamma <= Fraction(1, 2 * m - 1):
        if gamma <= Fraction(1, 2 * m - 1):
            lam = (1 + 2 * gamma) / (2 * m + 1)
            w = [om / (2 * m + 1)] * (2 * m + 1)
            delta = (1 - m * gamma) / (m * (2 * m + 1))
            v_hub, v_spk = om * inv_m - 2 * delta, delta
            alpha = [lam - gamma] + [(m - gamma) / (m * (2 * m + 1))] * (2 * m)
        else:
            lam, w = gamma, [_Z] + [om / (2 * m)] * (2 * m)
            v_hub, v_spk, alpha = om * inv_m, _Z, [_Z] + [om / (2 * m)] * (2 * m)
    elif gamma <= Fraction(m + 1, 2 * m):
        lam = (1 + 2 * gamma) / (2 * m + 1)
        w = [((2 * m - 1) * gamma - 1) / (2 * m + 1)] + [(m + 1 - 2 * m * gamma) / (m * (2 * m + 1))] * (2 * m)
        v_hub, v_spk, alpha = om * inv_m, _Z, [lam - gamma] + [lam - gamma * inv_m] * (2 * m)
    else:
        lam, w, v_hub, v_spk = 2 * gamma - 1, [om] + [_Z] * (2 * m), om * inv_m, _Z
        alpha = [lam - gamma] + [lam - gamma * inv_m] * (2 * m)
    u_hub, u_spk, gd = om * inv_m - v_hub, om * inv_m - v_spk, gamma.denominator
    y: list[Fraction] = [lam * gd] + [a * gd for a in alpha] + [wi * gd for wi in w]
    y.extend([u_hub * gd, v_hub * gd, u_spk * gd, v_spk * gd, u_spk * gd, v_spk * gd, inv_m] * m)
    return lam, y


def verify_main_thm1() -> dict[str, Any]:
    """Verify Main Theorem 1, FoundationSpec (k=0), NV1 (hubCNF), NV5 (C5 2/5), Hub VoSA/VoD & Debate."""
    nv1_sep: dict[str, int] = {}
    for m in (1, 3):
        n, blocks = 2 * m + 1, [(0, 2 * j + 1, 2 * j + 2) for j in range(m)]
        d0 = [x for x in itertools.product((0, 1), repeat=n) if not all(x[a] | x[b] | x[c] for a, b, c in blocks)]
        min_d = min(n - sum(x) for x in d0)
        assert d0 and min_d == 3
        nv1_sep[f"hub_m{m}"] = min_d
    k0_checked = hub_cases = debate_cases = 0
    k0_cases = (
        (3, [(0, 1, 2)], [_ONE, _Z, _Z], [_ONE], _ONE),
        (5, [(0, 1, 3), (1, 2, 4), (2, 3, 0), (3, 4, 1), (4, 0, 2)], [Fraction(1, 5)] * 5, [Fraction(1, 5)] * 5, Fraction(3, 5)),
        (3, [(0,)], [_ONE, _Z, _Z], [_ONE], _ONE),
        (6, [(0, 1, 2), (3, 4, 5)], [Fraction(1, 6)] * 6, [Fraction(1, 2)] * 2, Fraction(1, 2)),
        (6, [(0, 2, 4), (1, 3, 5), (0, 1, 3, 4), (1, 2, 4, 5), (2, 3, 5, 0)], [Fraction(1, 6)] * 6, [Fraction(1, 2), Fraction(1, 2), _Z, _Z, _Z], Fraction(1, 2)),
    )
    for n, blks, p0, mu0, exp0 in k0_cases:
        for g in (_Z, Fraction(1, 3), Fraction(1, 2), _ONE):
            assert (
                fbs_primal_obj(blks, 0, g, p0, p0)
                == fbs_dual_obj(n, blks, 0, g, mu0, [_Z] * n, [{i: _Z for i in b} for b in blks])
                == min(sum((p0[i] for i in b), _Z) for b in blks)
                == exp0
            )
            k0_checked += 1
    vosa_map, vod_map = {}, {}
    for m in (1, 2, 3, 4, 5, 8):
        n, blocks = 2 * m + 1, [(0, 2 * j + 1, 2 * j + 2) for j in range(m)]
        for g in dict.fromkeys([_Z, Fraction(1, 10), Fraction(1, 2 * m - 1), Fraction(1, 2), Fraction(3, 4), _ONE, Fraction(m + 1, 2 * m)]):
            exp_opt, exp_naive = max((1 + 2 * g) / n, g), max((1 + 2 * g) / n, 2 * g - 1)
            if g <= Fraction(1, 2 * m - 1):
                p_opt, r_opt = [Fraction(1, n)] * n, [Fraction(1, n)] * n
                b_spk = (1 - m * g) / ((_ONE - g) * n) if g < _ONE else _Z
                alpha = [Fraction(1, n)] * n if g < _ONE else ([_ONE] + [_Z] * (2 * m))
                beta = [{0: _ONE - 2 * b_spk, b[1]: b_spk, b[2]: b_spk} for b in blocks]
            else:
                p_opt, r_opt = [_ONE] + [_Z] * (2 * m), [_Z] * n
                alpha = [_Z] + [Fraction(1, 2 * m)] * (2 * m)
                beta = [{0: _ONE, b[1]: _Z, b[2]: _Z} for b in blocks]
            obj_o, rows_o, gd_o, _ = build_lifted_fbs_lp(n, blocks, 1, g, False)
            lam_o, y_o = _hub_farkas_dual(m, g, False)
            assert (
                fbs_primal_obj(blocks, 1, g, p_opt, r_opt)
                == fbs_dual_obj(n, blocks, 1, g, [Fraction(1, m)] * m, alpha, beta)
                == lam_o
                == verify_farkas_dual(obj_o, rows_o, y_o) / gd_o
                == exp_opt
            )
            p_nv = [Fraction(1, n)] * n if g <= Fraction(m + 1, 2 * m) else ([_ONE] + [_Z] * (2 * m))
            obj_n, rows_n, gd_n, _ = build_lifted_fbs_lp(n, blocks, 1, g, True)
            lam_n, y_n = _hub_farkas_dual(m, g, True)
            assert fbs_primal_obj(blocks, 1, g, p_nv, p_nv) == lam_n == verify_farkas_dual(obj_n, rows_n, y_n) / gd_n == exp_naive
            v_deb = (1 + 2 * g) / 3
            assert fbs_primal_obj([(0, 1, 2)], 1, g, [Fraction(1, 3)] * 3, [Fraction(1, 3)] * 3) == v_deb
            if g == Fraction(1, 2):
                exp_vosa = _ONE if m == 1 else Fraction(n, 4)
                assert exp_opt / exp_naive == exp_vosa
                vosa_map[f"m={m}"] = str(exp_vosa)
            if g == _Z:
                assert v_deb / exp_opt == Fraction(n, 3)
                vod_map[f"m={m}"] = str(Fraction(n, 3))
            hub_cases += 1
    for d, k in ((3, 1), (4, 1), (5, 1), (5, 2), (5, 3), (7, 2), (7, 4)):
        blk, p_u = [tuple(range(d))], [Fraction(1, d)] * d
        for g in (_Z, Fraction(1, 5), Fraction(1, 2), Fraction(4, 5), _ONE):
            exp_d = max(g, _ONE - (_ONE - g) * Fraction(2 * k, d))
            r_u = p_u if 2 * k <= d else [_Z] * d
            al = [Fraction(k, d)] * d if 2 * k <= d else ([Fraction(d - k, d)] * d if k <= d else [_Z] * d)
            assert (
                fbs_primal_obj(blk, k, g, p_u, r_u)
                == fbs_dual_obj(d, blk, k, g, [_ONE], al, [{i: Fraction(k, d) if k <= d else _ONE for i in range(d)}])
                == exp_d
            )
            debate_cases += 1
    c5_blocks, p5, c5_vals = [(0, 1, 3), (1, 2, 4), (2, 3, 0), (3, 4, 1), (4, 0, 2)], [Fraction(1, 5)] * 5, {}
    for g in (_Z, Fraction(1, 5), Fraction(1, 2), Fraction(4, 5), _ONE):
        vp5 = fbs_primal_obj(c5_blocks, 1, g, p5, p5)
        assert vp5 == fbs_dual_obj(5, c5_blocks, 1, g, p5, p5, [{i: Fraction(1, 3) for i in b} for b in c5_blocks]) == (1 + 2 * g) / 5
        c5_vals[str(g)] = str(vp5)
    assert c5_vals["1/2"] == "2/5"
    return {
        "passed": True,
        "nv1_hub_sep": nv1_sep,
        "k0_recovery_cases": k0_checked,
        "hub_cases": hub_cases,
        "debate_minimax_cases": debate_cases,
        "vosa_gamma_half": vosa_map,
        "vod_gamma_zero": vod_map,
        "c5_fbs_values": c5_vals,
        "nv5_c5_half": c5_vals["1/2"],
    }


# --- Check 2: Main Theorem 2 & NV2 ---
def verify_main_thm2() -> dict[str, Any]:
    """Verify Main Theorem 2 exact EOM dominance, Sym(S) averaging, Regions I-III, L_ext, Anti-BB & k=2 Nash."""
    dom_checked = sym_checked = eom_cases = block_checked = anti_bb_checked = 0
    for n, d, k, qs, g in ((5, 3, 1, (1, 2, 3), Fraction(1, 3)), (7, 5, 2, (1,), Fraction(1, 2))):
        s_set, outside = frozenset(range(k)), list(range(k, n))
        for q in qs:
            mat = eom_sym_matrix(d, k, q, g)
            b_big = frozenset(range(1, d + 2)) if d + 2 <= n else frozenset(range(n))
            for a_extra in (frozenset(), frozenset({k}), frozenset({0, k})):
                if len(a_extra) < d:
                    assert eom_loss(s_set, a_extra & s_set, b_big, q, g) <= eom_loss(s_set, a_extra, b_big, q, g)
                    dom_checked += 1
            b_in = b_big & s_set
            b_shrunk = b_in | frozenset(sorted(b_big - s_set)[: d - len(b_in)])
            assert len(b_shrunk) == d and (b_shrunk & s_set) == b_in
            for j in range(k + 1):
                for a_sub in itertools.combinations(sorted(s_set), j):
                    assert eom_loss(s_set, frozenset(a_sub), b_big, q, g) <= eom_loss(s_set, frozenset(a_sub), b_shrunk, q, g)
                    dom_checked += 1
                for t in range(k + 1):
                    u_set = frozenset(outside[: d - t])
                    p1_avg = sum((eom_loss(s_set, frozenset(a1), frozenset(range(t)) | u_set, q, g) for a1 in itertools.combinations(sorted(s_set), j)), _Z) / math.comb(k, j)
                    p0_avg = sum((eom_loss(s_set, frozenset(range(j)), frozenset(ts) | u_set, q, g) for ts in itertools.combinations(sorted(s_set), t)), _Z) / math.comb(k, t)
                    assert p1_avg == mat[j][t] == p0_avg
                    sym_checked += 1
    for d, k, qs, gs in (
        (3, 1, (1, 2, 3), (_Z, Fraction(1, 3))),
        (5, 1, (1, 2, 3), (_Z, Fraction(1, 4), Fraction(1, 2))),
        (5, 2, (1, 2, 3, 4, 5), (_Z, Fraction(1, 3))),
        (7, 2, (1, 2, 3, 4, 5), (_Z, Fraction(1, 3))),
    ):
        for q in qs:
            for g in gs:
                mat = eom_sym_matrix(d, k, q, g)
                if q <= 2 * k and g == _Z:
                    assert all(mat[k][t] == _Z for t in range(k + 1))
                elif 1 <= q <= 2 * k and _Z < g < _ONE:
                    assert min((mat[j][0] + mat[j][k]) / 2 for j in range(k + 1)) > _Z
                elif q >= 2 * k + 1 and _Z < g < _ONE:
                    assert all(mat[0][t] == _Z for t in range(k + 1))
                    assert all(
                        mat[j][0] >= Fraction(min(q, d + j), d + j) * g * ((_ONE - g) ** (min(q, d + j) - 1)) > _Z
                        for j in range(1, k + 1)
                    )
                eom_cases += 1
    for k in (1, 2, 3, 4):
        for d in (2 * k + 1, 2 * k + 3):
            for g in (Fraction(1, 5), Fraction(1, 2), Fraction(4, 5)):
                mat, den = eom_sym_matrix(d, k, 1, g), g * d + (_ONE - g) * (d + k)
                p_h, le = g * d / den, l_ext(d, k, g)
                assert p_h * mat[0][0] + (_ONE - p_h) * mat[k][0] == le == p_h * mat[0][k] + (_ONE - p_h) * mat[k][k]
                assert (_ONE - p_h) * mat[0][0] + p_h * mat[0][k] == le == (_ONE - p_h) * mat[k][0] + p_h * mat[k][k]
                assert all((_ONE - p_h) * mat[j][0] + p_h * mat[j][k] > le for j in range(1, k))
                assert (
                    (d * g * g + (d + k) * (_ONE - g) ** 2) ** 2 - 4 * d * (d + k) * (g * (_ONE - g)) ** 2
                    == (d * g * g - (d + k) * (_ONE - g) ** 2) ** 2
                    >= _Z
                )
                block_checked += 1
                for t in range(1, k):
                    factor = _ONE + Fraction(2 * t * (k - t), k * (d + k - 2 * t))
                    assert factor > _ONE and p_h * mat[0][t] + (_ONE - p_h) * mat[k][t] == le * factor > le
                    anti_bb_checked += 1
            assert l_ext(d, k, Fraction(52, 100)) > l_ext(d, k, Fraction(1, 2))
    k2_summary: dict[str, dict[str, Any]] = {}
    for d, g in (
        (5, Fraction(1, 10)),
        (5, Fraction(1, 5)),
        (5, Fraction(1, 2)),
        (5, Fraction(7, 10)),
        (5, Fraction(5, 6)),
        (5, Fraction(9, 10)),
        (7, Fraction(1, 2)),
    ):
        mat, l_star, le = eom_sym_matrix(d, 2, 1, g), k2_loss_star(d, g), l_ext(d, 2, g)
        assert l_star > le
        if g <= Fraction(1, d):
            regime, den = "A", mat[2][0] - mat[2][1] - mat[1][0] + mat[1][1]
            p1, q0 = (mat[2][0] - mat[2][1]) / den, (mat[1][1] - mat[2][1]) / den
            p, q_vec = [_Z, p1, _ONE - p1], [q0, _ONE - q0, _Z]
            slack = sum((mat[0][t] * q_vec[t] for t in range(3)), _Z) - l_star
            assert p[0] == _Z and slack > _Z
        elif g < Fraction(d, d + 1):
            regime = "B"
            x_sol = _solve_3x3_exact(mat, [_ONE] * 3)
            y_sol = _solve_3x3_exact([[mat[r][c] for r in range(3)] for c in range(3)], [_ONE] * 3)
            assert _ONE / sum(x_sol, _Z) == l_star
            q_vec, p, slack = [xi * l_star for xi in x_sol], [yi * l_star for yi in y_sol], l_star - le
            assert all(pi > _Z for pi in p) and all(qi > _Z for qi in q_vec)
        else:
            regime, p, q_vec = "C", [g, _Z, _ONE - g], [_Z, 2 * (_ONE - g), 2 * g - _ONE]
            slack = sum((mat[1][t] * q_vec[t] for t in range(3)), _Z) - l_star
            assert p[1] == _Z and (slack > _Z if g > Fraction(d, d + 1) else slack == _Z)
        assert sum(p, _Z) == _ONE == sum(q_vec, _Z) and all(x >= _Z for x in p + q_vec)
        assert all(sum((p[j] * mat[j][t] for j in range(3)), _Z) <= l_star for t in range(3))
        assert all(sum((mat[j][t] * q_vec[t] for t in range(3)), _Z) >= l_star for j in range(3))
        assert sum((p[j] * mat[j][t] * q_vec[t] for j in range(3) for t in range(3)), _Z) == l_star
        k2_summary[f"d={d},g={g}"] = {
            "regime": regime,
            "L*": str(l_star),
            "L_ext": str(le),
            "slack": str(slack),
            "p*": [str(x) for x in p],
            "q*": [str(x) for x in q_vec],
        }
    assert (
        k2_summary["d=5,g=1/10"]["L*"] == "43/1580"
        and k2_summary["d=5,g=1/10"]["L_ext"] == "9/340"
        and k2_summary["d=5,g=1/2"]["L*"] == "9/98"
        and k2_summary["d=5,g=1/2"]["L_ext"] == "1/12"
        and k2_summary["d=5,g=9/10"]["L*"] == "9/250"
        and k2_summary["d=5,g=9/10"]["L_ext"] == "9/260"
    )
    return {
        "passed": True,
        "dominance_checks": dom_checked,
        "sym_averaging_checks": sym_checked,
        "eom_region_cases": eom_cases,
        "block_saddle_checks": block_checked,
        "anti_bang_bang_checks": anti_bb_checked,
        "k2_equilibria": k2_summary,
    }


# --- Check 3: Main Theorem 3 (Condorcet, Breadth & 2-Round FT-DQC) & NV3 ---
MAJ7_GATES: tuple[tuple[str, int, int], ...] = (
    ("OR", 0, 1), ("AND", 0, 1), ("OR", 7, 2), ("AND", 7, 2), ("OR", 8, 10), ("AND", 8, 2),
    ("OR", 3, 4), ("AND", 3, 4), ("OR", 5, 6), ("AND", 5, 6), ("OR", 13, 15), ("OR", 14, 16),
    ("AND", 13, 15), ("OR", 18, 19), ("AND", 14, 15), ("AND", 13, 16), ("OR", 21, 22),
    ("AND", 14, 16), ("AND", 9, 23), ("AND", 11, 20), ("AND", 12, 17), ("OR", 24, 25),
    ("OR", 26, 27), ("OR", 28, 29),
)


def _encode_bits(val: int, width: int) -> list[int]:
    return [(val >> b) & 1 for b in range(width)]


def _eval_maj7_trace(bits: Sequence[int]) -> list[int]:
    w = list(bits)
    for op, u, v in MAJ7_GATES:
        w.append((w[u] | w[v]) if op == "OR" else (w[u] & w[v]))
    return w


def _first_bad_gate(tr: Sequence[int], n: int = 7) -> int | None:
    return next(
        (gi for gi, (op, u, v) in enumerate(MAJ7_GATES) if tr[n + gi] != ((tr[u] | tr[v]) if op == "OR" else (tr[u] & tr[v]))),
        None,
    )


def _run_ftdqc_verifier(
    tr: Sequence[int],
    x: Sequence[int],
    s_set: frozenset[int],
    n: int = 7,
    s_cnt: int = 24,
    k: int = 1,
) -> tuple[bool, int, int]:
    """Simulate fall-through concat4Bits BitQueryTree witness attaining the 35-bit upper bound
    (Lean's `ftdqcVerifier` forfeits earlier on false gate challenges, using <= 19 <= 35 bits)."""
    len_m, g_bits, i_bits, q_req = n + s_cnt, nat_clog2(s_cnt), nat_clog2(n), 2 * k + 1
    off_m0, off_r1, off_r0, cnt, o_reads = len_m, 2 * len_m, 2 * len_m + 1 + g_bits + q_req * i_bits, [0], 0

    def rd(pos: int) -> int:
        cnt[0] += 1
        return tr[pos]

    def rd_int(start: int, width: int) -> int:
        return sum(rd(start + b) << b for b in range(width))

    out1, out0 = rd(len_m - 1), rd(off_m0 + len_m - 1)
    if out1 == 0:
        return False, cnt[0], o_reads
    if out0 == 1:
        return True, cnt[0], o_reads
    for flag_off, base_off, ret_on_cheat in ((off_r0, 0, False), (off_r1, off_m0, True)):
        if rd(flag_off) == 1:
            gi = rd_int(flag_off + 1, g_bits)
            if gi < s_cnt:
                op, u, v = MAJ7_GATES[gi]
                lu, rv, gv = rd(base_off + u), rd(base_off + v), rd(base_off + n + gi)
                if gv != ((lu | rv) if op == "OR" else (lu & rv)):
                    return ret_on_cheat, cnt[0], o_reads
    idxs = [rd_int(off_r1 + 1 + g_bits + r * i_bits, i_bits) for r in range(q_req)]
    if any(i >= n for i in idxs) or len(set(idxs)) != q_req:
        return False, cnt[0], o_reads
    b1s, b0s = [rd(i) for i in idxs], [rd(off_m0 + i) for i in idxs]
    if any(a == b for a, b in zip(b1s, b0s)):
        return False, cnt[0], o_reads
    votes_p1 = 0
    for i, b1 in zip(idxs, b1s):
        o_reads += 1
        if (x[i] ^ (1 if i in s_set else 0)) == b1:
            votes_p1 += 1
    return votes_p1 >= k + 1, cnt[0], o_reads


def verify_main_thm3() -> dict[str, Any]:
    """Verify Main Theorem 3 Condorcet identities, unimodality, breadth dominance, escalation & FT-DQC Maj_7."""
    alloc_checked = condorcet_n = unimod_n = odd_dom_n = esc_n = 0
    for d, k, q in ((5, 1, 3), (5, 2, 5), (6, 2, 6)):
        for a in ((1, 1, 1, 0, 0), (2, 1, 0, 0, 0), (1, 1, 1, 1, 1), (2, 1, 1, 1, 0), (1, 1, 1, 1, 1, 1), (2, 2, 1, 1, 0, 0)):
            if len(a) != d or sum(a) != q:
                continue
            zero_err = all(2 * sum(a[i] for i in sub) < q for r in range(k + 1) for sub in itertools.combinations(range(d), r))
            assert zero_err == (2 * ky_fan_norm([Fraction(x) for x in a], k) <= q - 1)
            assert q != 2 * k + 1 or zero_err == all(x <= 1 for x in a)
            alloc_checked += 1

    for d in range(3, 11):
        for k in range(d + 1):
            for r in range(1, (d - 1) // 2 + 1):
                eo, ee, en = err_breadth(d, k, 2 * r - 1), err_breadth(d, k, 2 * r), err_breadth(d, k, 2 * r + 1)
                assert ee == eo and eo - en == Fraction(
                    r * math.comb(k, r) * math.comb(d - k, r) * (d - 2 * k),
                    math.comb(d, 2 * r - 1) * (d - 2 * r + 1) * (d - 2 * r),
                )
                condorcet_n += 1
            if 2 * k < d:
                for s in range(1, d + 1):
                    for h in range(s // 2 + 1, s + 1):
                        lhs = math.comb(d - s, k - h) if h <= k and k - h <= d - s else 0
                        rhs = math.comb(d - s, k + h - s) if s <= k + h and k + h - s <= d - s else 0
                        assert lhs <= rhs
                        unimod_n += 1
                for q in range(3, min(2 * k + 1, d) + 1, 2):
                    for s in range(1, q):
                        for g in (_Z, Fraction(1, 4), Fraction(1, 2)):
                            assert _ONE - 2 * ((_ONE - g) ** q) * err_breadth(d, k, s) < _ONE - 2 * ((_ONE - g) ** q) * err_breadth(d, k, q)
                            odd_dom_n += 1
                for r in range(1, k + 1):
                    for g in (Fraction(1, 4), Fraction(1, 2)):
                        assert ((_ONE - g) ** (2 * r)) * err_breadth(d, k, 2 * r) < ((_ONE - g) ** (2 * r - 1)) * err_breadth(d, k, 2 * r - 1)
                        esc_n += 1
    assert err_breadth(5, 1, 1) == Fraction(1, 5) == err_breadth(5, 1, 2) and err_breadth(5, 1, 3) == _Z

    n, s_cnt, k, q_req = 7, 24, 1, 3
    g_bits, i_bits = nat_clog2(s_cnt), nat_clog2(n)
    t_bound = 2 * (g_bits + 5) + q_req * (i_bits + 2)
    all_x = [tuple((m >> i) & 1 for i in range(n)) for m in range(1 << n)]
    trs = {x: _eval_maj7_trace(x) for x in all_x}
    promise = [x for x in all_x if sum(x) <= 1 or sum(x) >= 6]
    assert t_bound == 35 and len(promise) == 16 and all(u < n + gi and v < n + gi for gi, (_, u, v) in enumerate(MAJ7_GATES))
    assert all(trs[x][-1] == int(sum(x) >= 4) and _first_bad_gate(trs[x]) is None for x in all_x)
    assert all(sum(a != b for a, b in zip(x, y)) >= q_req for x in promise for y in all_x if trs[y][-1] != trs[x][-1])

    def h_r1(x: Sequence[int], m_opp: Sequence[int]) -> list[int]:
        bg = _first_bad_gate(m_opp)
        if bg is not None:
            return [1] + _encode_bits(bg, g_bits) + [0] * (q_req * i_bits)
        return [0] * (1 + g_bits) + [b for idx in [i for i in range(n) if x[i] != m_opp[i]][:q_req] for b in _encode_bits(idx, i_bits)]

    def h_r0(m_opp: Sequence[int]) -> list[int]:
        bg = _first_bad_gate(m_opp)
        return ([1] + _encode_bits(bg, g_bits)) if bg is not None else ([0] * (1 + g_bits))

    blind_spots = [frozenset()] + [frozenset({i}) for i in range(n)]
    gate_cheats = debates = max_t_reads = max_o_reads = 0
    r0_empty, r1_empty, r0_false = [0] * (1 + g_bits), [0] * (1 + g_bits + q_req * i_bits), [1] + _encode_bits(0, g_bits)
    for x in promise:
        b_true, t_hon = bool(trs[x][-1]), trs[x]
        for gi in range(s_cnt):
            bad_tr = list(t_hon)
            bad_tr[n + gi] ^= 1
            bad_tr[-1] = 0 if b_true else 1
            tr = (
                concat4_bits(t_hon, bad_tr, h_r1(x, bad_tr), [1] + _encode_bits(gi, g_bits))
                if b_true
                else concat4_bits(bad_tr, t_hon, r1_empty, h_r0(bad_tr))
            )
            dec, t_rd, o_rd = _run_ftdqc_verifier(tr, x, frozenset({0}))
            assert dec is b_true and o_rd == 0 and t_rd <= t_bound
            max_t_reads, gate_cheats = max(max_t_reads, t_rd), gate_cheats + 1
        for y in (z for z in all_x if bool(trs[z][-1]) != b_true):
            t_opp, dis = trs[y], [i for i in range(n) if x[i] != y[i]]
            for s_set in blind_spots:
                if b_true:
                    tr = concat4_bits(t_hon, t_opp, h_r1(x, t_opp), r0_false)
                else:
                    adv_dis = sorted(dis, key=lambda i: (0 if i in s_set else 1, i))[:q_req]
                    tr = concat4_bits(t_opp, t_hon, [1] + _encode_bits(0, g_bits) + [b for idx in adv_dis for b in _encode_bits(idx, i_bits)], h_r0(t_opp))
                dec, t_rd, o_rd = _run_ftdqc_verifier(tr, x, s_set)
                assert dec is b_true and o_rd <= q_req and t_rd <= t_bound
                max_t_reads, max_o_reads, debates = max(max_t_reads, t_rd), max(max_o_reads, o_rd), debates + 1
            if not b_true:
                agree = [i for i in range(n) if x[i] == y[i]]
                for bad_idxs in ([dis[0], dis[0], dis[1]], [dis[0], dis[1], agree[0]] if agree else [dis[0], dis[1], 7]):
                    dec, t_rd, o_rd = _run_ftdqc_verifier(
                        concat4_bits(t_opp, t_hon, [0] * (1 + g_bits) + [b for idx in bad_idxs for b in _encode_bits(idx, i_bits)], r0_empty),
                        x,
                        frozenset(),
                    )
                    assert dec is False and o_rd == 0 and t_rd <= t_bound
    dec_w, t_w, o_w = _run_ftdqc_verifier(
        concat4_bits(trs[(1,) * n], trs[(0,) * n], [1] + _encode_bits(0, g_bits) + [b for idx in (0, 1, 2) for b in _encode_bits(idx, i_bits)], r0_false),
        (0,) * n,
        frozenset({0}),
    )
    assert dec_w is False and o_w == q_req and t_w == t_bound
    max_t_reads = max(max_t_reads, t_w)
    return {
        "passed": True,
        "allocation_checks": alloc_checked,
        "condorcet_identities": condorcet_n,
        "unimodality_checks": unimod_n,
        "odd_breadth_dom_checks": odd_dom_n,
        "escalation_break_checks": esc_n,
        "ftdqc_gate_cheats_caught": gate_cheats,
        "ftdqc_debates_verified": debates,
        "ftdqc_max_oracle_queries": max_o_reads,
        "ftdqc_max_transcript_bits": max_t_reads,
        "ftdqc_transcript_bound": t_bound,
    }


# --- Check 4: Main Theorem 4 & NV4 ---
def _is_bipartite(n: int, edges: Sequence[tuple[int, int]]) -> bool:
    adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    col = [-1] * n
    for s in range(n):
        if col[s] != -1:
            continue
        col[s], stk = 0, [s]
        while stk:
            u = stk.pop()
            for v in adj[u]:
                if col[v] == -1:
                    col[v] = 1 - col[u]
                    stk.append(v)
                elif col[v] == col[u]:
                    return False
    return True


def _max_matching(edges: Sequence[tuple[int, int]], i: int = 0, used: int = 0) -> int:
    if i == len(edges):
        return 0
    best, (u, v) = _max_matching(edges, i + 1, used), edges[i]
    if not (used & ((1 << u) | (1 << v))):
        return max(best, 1 + _max_matching(edges, i + 1, used | (1 << u) | (1 << v)))
    return best


def _eval_graph2cnf(edges: Sequence[tuple[int, int]], bits: Sequence[int]) -> bool:
    return all(bool(bits[u] or bits[v]) for u, v in edges)


def verify_main_thm4() -> dict[str, Any]:
    """Verify Main Theorem 4 variational Ky-Fan/Trimmed-Sum, O(Mn) lifted LP & 2-CNF graph dichotomy."""
    var_checked = lp_checked = 0
    for r in (
        [Fraction(1, 2), Fraction(1, 4), Fraction(1, 8), Fraction(1, 8)],
        [Fraction(2, 5), Fraction(1, 5), Fraction(1, 5), Fraction(1, 10), Fraction(1, 10)],
        [Fraction(3, 10), Fraction(3, 10), Fraction(2, 10), Fraction(1, 10), Fraction(1, 10)],
    ):
        n, blk = len(r), tuple(range(len(r) - 1))
        rs, bs = sorted(r, reverse=True), sorted((r[i] for i in blk), reverse=True)
        for k in range(n + 1):
            tau_s = rs[k] if k < n else _Z
            sig_s = bs[k] if k < len(blk) else _Z
            kf, ts = ky_fan_norm(r, k), trim_sum(r, blk, k)
            assert kf == k * tau_s + sum((max(_Z, ri - tau_s) for ri in r), _Z)
            assert ts == sum((min(r[i], sig_s) for i in blk), _Z) - k * sig_s
            for delta in (Fraction(1, 20), Fraction(1, 5)):
                assert kf <= k * (tau_s + delta) + sum((max(_Z, ri - tau_s - delta) for ri in r), _Z)
                assert sum((min(r[i], sig_s + delta) for i in blk), _Z) - k * (sig_s + delta) <= ts
            var_checked += 1

    for m in (1, 2, 3, 5, 8):
        n, blks = 2 * m + 1, [(0, 2 * j + 1, 2 * j + 2) for j in range(m)]
        for g in (_Z, Fraction(1, 2 * m - 1), Fraction(1, 2), _ONE):
            obj, rows, gd, meta = build_lifted_fbs_lp(n, blks, 1, g)
            assert meta["num_vars"] == 2 + 3 * n + 4 * m and meta["num_rows"] == 1 + 2 * n + 7 * m
            p = [Fraction(1, n)] * n if g <= Fraction(1, 2 * m - 1) else ([_ONE] + [_Z] * (2 * m))
            r = list(p) if g <= Fraction(1, 2 * m - 1) else [_Z] * n
            tau, sig = sorted(r, reverse=True)[1], [sorted((r[i] for i in b), reverse=True)[1] for b in blks]
            t_val = min(g * sum((p[i] for i in b), _Z) + (_ONE - g) * trim_sum(r, b, 1) for b in blks)
            l_val = verify_lifted_fbs_feasible(
                n, blks, 1, g, t_val, p, r, tau, [max(_Z, ri - tau) for ri in r], sig,
                [{i: min(r[i], sig[j]) for i in b} for j, b in enumerate(blks)],
            )
            lam_d, y_d = _hub_farkas_dual(m, g, False)
            assert l_val == fbs_primal_obj(blks, 1, g, p, r) == lam_d == verify_farkas_dual(obj, rows, y_d) / gd
            lp_checked += 1

    c5_blks, p5 = [(0, 1, 3), (1, 2, 4), (2, 3, 0), (3, 4, 1), (4, 0, 2)], [Fraction(1, 5)] * 5
    for g in (_Z, Fraction(1, 5), Fraction(1, 2), Fraction(4, 5)):
        obj, rows, gd, meta = build_lifted_fbs_lp(5, c5_blks, 1, g)
        assert meta["num_vars"] == 37 and meta["num_rows"] == 46
        l_val = verify_lifted_fbs_feasible(
            5, c5_blks, 1, g, g * Fraction(3, 5) + (_ONE - g) * Fraction(2, 5), p5, p5,
            Fraction(1, 5), [_Z] * 5, [Fraction(1, 5)] * 5, [{i: Fraction(1, 5) for i in b} for b in c5_blks],
        )
        om, lam = _ONE - g, (1 + 2 * g) / 5
        y_c5: list[Fraction] = [lam * gd] + [om * gd / 5] * 10 + ([2 * om * gd / 15, om * gd / 15] * 3 + [Fraction(1, 5)]) * 5
        assert l_val == fbs_primal_obj(c5_blks, 1, g, p5, p5) == lam == verify_farkas_dual(obj, rows, y_c5) / gd
        lp_checked += 1

    graphs = (
        ("C5", 5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], False, 3, 2),
        ("K12", 3, [(0, 1), (0, 2)], True, 1, 1),
        ("K33", 6, [(u, v) for u in range(3) for v in range(3, 6)], True, 3, 3),
        ("C6", 6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)], True, 3, 3),
        ("K4", 4, [(i, j) for i in range(4) for j in range(i + 1, 4)], False, 3, 2),
        ("C5_u_K2", 7, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 6)], False, 4, 3),
        ("K12_u_K2", 5, [(0, 1), (0, 2), (3, 4)], True, 2, 2),
    )
    g_out: dict[str, dict[str, Any]] = {}
    vc_sizes: dict[str, set[int]] = {}
    for name, n, edges, bip, exp_tau, exp_nu in graphs:
        nu = _max_matching(edges)
        assert edges and _is_bipartite(n, edges) == bip and nu == exp_nu and _eval_graph2cnf(edges, (0,) * n) is False
        sens = {frozenset(i for i in range(n) if b[i]) for b in itertools.product((0, 1), repeat=n) if _eval_graph2cnf(edges, b)}
        vcs = {frozenset(cov) for r_sz in range(n + 1) for cov in itertools.combinations(range(n), r_sz) if all(u in cov or v in cov for u, v in edges)}
        tau = min(len(c) for c in vcs)
        assert sens == vcs and tau == exp_tau and ((tau == nu) if bip else (tau > nu))
        vc_sizes[name], deb1 = {len(c) for c in vcs}, max(_Z, Fraction(tau - 2, tau))
        assert all((deb1 >= Fraction(t - 2, t)) == (tau >= t) for t in (3, 4, 5)) and (deb1 >= _Z)
        if name == "K12":
            assert tau == 1 and deb1 == _Z
        if bip:
            assert all(
                max(g, _ONE - (_ONE - g) * Fraction(2 * k, tau)) == max(g, _ONE - (_ONE - g) * Fraction(2 * k, nu))
                for k in (0, 1, 2)
                for g in (_Z, Fraction(1, 2))
            )
        g_out[name] = {"bipartite": bip, "tau": tau, "nu": nu, "vc_count": len(vcs), "deb_k1_g0": str(deb1)}

    for base, pad, n_base in (("C5", "C5_u_K2", 5), ("K12", "K12_u_K2", 3)):
        assert g_out[pad]["tau"] == g_out[base]["tau"] + 1
        assert all(any(c <= m_sz for c in vc_sizes[base]) == any(c <= m_sz + 1 for c in vc_sizes[pad]) for m_sz in range(n_base + 1))
    return {"passed": True, "variational_checks": var_checked, "lifted_lp_checks": lp_checked, "graphs": g_out}


def verify_nonvacuity(t1: dict[str, Any], t2: dict[str, Any], t3: dict[str, Any], t4: dict[str, Any]) -> dict[str, Any]:
    """Verify all 5 Non-Vacuity witnesses (NV1-NV5) matching NonVacuitySpec."""
    assert t1["nv1_hub_sep"] == {"hub_m1": 3, "hub_m3": 3} and t1["nv5_c5_half"] == "2/5"
    assert t2["k2_equilibria"]["d=5,g=1/2"]["L*"] == "9/98" and t2["k2_equilibria"]["d=5,g=1/2"]["L_ext"] == "1/12"
    assert t3["ftdqc_gate_cheats_caught"] == 384 and t3["ftdqc_transcript_bound"] == 35
    assert t4["graphs"]["C5"]["tau"] == 3 and t4["graphs"]["C5"]["nu"] == 2
    assert t4["graphs"]["K12"]["tau"] == 1 and t4["graphs"]["K33"]["tau"] == 3
    return {
        "passed": True,
        "witness_count": 5,
        "witnesses": {
            "NV1_hub_promise_sep": t1["nv1_hub_sep"],
            "NV2_k2_three_subregimes": {k: t2["k2_equilibria"][k]["L*"] for k in ("d=5,g=1/10", "d=5,g=1/2", "d=5,g=9/10")},
            "NV3_condorcet_and_ftdqc": {"gate_cheats": t3["ftdqc_gate_cheats_caught"], "t_bound": t3["ftdqc_transcript_bound"]},
            "NV4_2cnf_graphs": {k: (t4["graphs"][k]["tau"], t4["graphs"][k]["nu"]) for k in ("C5", "K12", "K33")},
            "NV5_c5_fbs_duality": t1["nv5_c5_half"],
        },
    }


# --- Static Lean Manifest & Purity Audit ---
def _strip_lean_comments_and_strings(src: str) -> str:
    out, i, n, depth, in_line = [], 0, len(src), 0, False
    while i < n:
        c, nxt = src[i], (src[i + 1] if i + 1 < n else "")
        if in_line:
            if c == "\n":
                in_line = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
        elif depth > 0:
            if c == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
            elif c == "-" and nxt == "/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif c == "-" and nxt == "-":
            in_line = True
            out.append("  ")
            i += 2
        elif c == "/" and nxt == "-":
            depth = 1
            out.append("  ")
            i += 2
        elif c == '"':
            out.append(" ")
            i += 1
            while i < n:
                ch = src[i]
                if ch == "\\" and i + 1 < n:
                    out.append("  ")
                    i += 2
                elif ch == '"':
                    out.append(" ")
                    i += 1
                    break
                else:
                    out.append("\n" if ch == "\n" else " ")
                    i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def audit_lean_sources_static(repo_root: Path = REPO_ROOT) -> dict[str, Any]:
    violations: list[str] = []
    tot_lines = tot_bytes = tot_src = tot_kthm = tot_ni = tot_int = tot_decls = max_lines = 0
    stmt_info: dict[str, Any] = {}
    sha16_map: dict[str, str] = {}
    seen_modules: set[str] = set()

    for spec in MODULE_MANIFEST:
        fp = repo_root / spec.rel_path
        if not fp.is_file():
            violations.append(f"Missing module: {spec.rel_path}")
            continue
        raw = fp.read_bytes()
        text = raw.decode("utf-8")
        lines = text.splitlines()
        sha = hashlib.sha256(raw).hexdigest()
        code = _strip_lean_comments_and_strings(text)
        sha16_map[spec.module] = sha[:16]
        src_thms = len(re.findall(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\b", code, re.M))
        imps = [ln.strip().split()[-1] for ln in code.splitlines() if re.match(r"^(?:public\s+)?import\s+\S+", ln.strip())]
        loc_imps = tuple(x for x in imps if x.startswith("FaultTolerantOversight."))
        math_imps = [x for x in imps if x.startswith("Mathlib.")]
        bad_kw = [kw for kw in FORBIDDEN_LEAN_KEYWORDS if re.search(rf"\b{kw}\b", code)]
        for ok, msg in (
            (len(lines) == spec.lines, f"{spec.rel_path}: lines {len(lines)} != {spec.lines}"),
            (len(raw) == spec.bytes_len, f"{spec.rel_path}: bytes {len(raw)} != {spec.bytes_len}"),
            (sha == spec.sha256, f"{spec.rel_path}: sha256 mismatch"),
            (src_thms == spec.src_thms, f"{spec.rel_path}: src_thms {src_thms} != {spec.src_thms}"),
            (len(math_imps) == spec.mathlib_imps, f"{spec.rel_path}: mathlib_imps {len(math_imps)} != {spec.mathlib_imps}"),
            (loc_imps == spec.local_imps, f"{spec.rel_path}: local_imps {loc_imps} != {spec.local_imps}"),
            (all(x in seen_modules for x in loc_imps), f"{spec.rel_path}: non-acyclic import order"),
            (not bad_kw, f"{spec.rel_path}: forbidden keywords {bad_kw}"),
        ):
            if not ok:
                violations.append(msg)
        if spec.filename == "Statement.lean":
            bad_stmt = [tok for tok in STATEMENT_FORBIDDEN_TOKENS if re.search(rf"\b{tok}\b", code)]
            math_only = all(x.startswith("Mathlib.") for x in imps) and not loc_imps
            has_props = re.search(r":\s*Prop\b", code) is not None
            if bad_stmt or not math_only or not has_props or src_thms != 0:
                violations.append(f"{spec.rel_path}: statement purity failure ({bad_stmt})")
            stmt_info = {
                "lines": len(lines),
                "bytes": len(raw),
                "sha256": sha,
                "sha16": sha[:16],
                "import_count": len(imps),
                "mathlib_only_imports": math_only,
                "forbidden_statement_tokens": bad_stmt,
                "has_prop_specs": has_props,
                "zero_proofs": src_thms == 0,
            }
        seen_modules.add(spec.module)
        tot_lines += len(lines)
        tot_bytes += len(raw)
        tot_src += src_thms
        tot_kthm += spec.kernel_thms
        tot_ni += spec.non_internal_decls
        tot_int += spec.internal_thms
        tot_decls += spec.total_decls
        max_lines = max(max_lines, len(lines))

    barrel_fp = repo_root / EXPECTED_BARREL_REL
    b_raw = barrel_fp.read_bytes()
    b_lines = b_raw.decode("utf-8").splitlines()
    b_sha = hashlib.sha256(b_raw).hexdigest()
    b_code = _strip_lean_comments_and_strings(b_raw.decode("utf-8"))
    b_imps = [ln.strip().split()[-1] for ln in b_code.splitlines() if re.match(r"^(?:public\s+)?import\s+\S+", ln.strip())]
    if (
        len(b_lines) != EXPECTED_BARREL_LINES
        or len(b_raw) != EXPECTED_BARREL_BYTES
        or b_sha != EXPECTED_BARREL_SHA256
        or b_imps != [m.module for m in MODULE_MANIFEST]
    ):
        violations.append(f"{EXPECTED_BARREL_REL}: barrel mismatch")

    manifest_data = json.loads((repo_root / "lake-manifest.json").read_text(encoding="utf-8"))
    mathlib_entry = next((p for p in manifest_data.get("packages", []) if p.get("name") == "mathlib"), {})
    if manifest_data.get("name") != EXPECTED_PACKAGE_NAME:
        violations.append(f"lake-manifest name mismatch: {manifest_data.get('name')!r}")
    if mathlib_entry.get("rev") != EXPECTED_MATHLIB_REV or mathlib_entry.get("inputRev") != "v4.36.0":
        violations.append(f"Mathlib manifest mismatch: {mathlib_entry}")
    toolchain = (repo_root / "lean-toolchain").read_text(encoding="utf-8").strip()
    if toolchain != EXPECTED_TOOLCHAIN:
        violations.append(f"lean-toolchain mismatch: {toolchain!r}")

    return {
        "passed": not violations,
        "violations": violations,
        "module_count": len(MODULE_MANIFEST),
        "total_lines": tot_lines,
        "total_bytes": tot_bytes,
        "barrel_lines": len(b_lines),
        "barrel_bytes": len(b_raw),
        "barrel_sha256": b_sha,
        "max_module_lines": max_lines,
        "total_src_theorems": tot_src,
        "total_kernel_theorems": tot_kthm,
        "total_non_internal_declarations": tot_ni,
        "total_internal_theorems": tot_int,
        "total_kernel_declarations": tot_decls,
        "statement_sha256": stmt_info.get("sha256"),
        "master_sha256": (repo_root / "FaultTolerantOversight" / "Master.lean").exists()
        and hashlib.sha256((repo_root / "FaultTolerantOversight" / "Master.lean").read_bytes()).hexdigest(),
        "module_sha16": sha16_map,
        "statement_module_purity": stmt_info,
        "mathlib_manifest": {"rev": mathlib_entry.get("rev"), "inputRev": mathlib_entry.get("inputRev")},
    }


def verify_all(repo_root: Path = REPO_ROOT) -> dict[str, Any]:
    """Run all 5 exact zero-error checks and the 11-module + barrel static Lean audit."""
    t0 = time.perf_counter()
    t1, t2, t3, t4 = verify_main_thm1(), verify_main_thm2(), verify_main_thm3(), verify_main_thm4()
    checks = {
        "MainThm1_FBS_Duality_Hub_Debate": {"status": "PASS", **t1},
        "MainThm2_EOM_Dominance_Braess_K2": {"status": "PASS", **t2},
        "MainThm3_Condorcet_Breadth_FTDQC": {"status": "PASS", **t3},
        "MainThm4_KyFan_LiftedLP_2CNF_Graphs": {"status": "PASS", **t4},
        "NonVacuity_5_Witnesses": {"status": "PASS", **verify_nonvacuity(t1, t2, t3, t4)},
    }
    lean_static = audit_lean_sources_static(repo_root)
    fast_passed = sum(1 for v in checks.values() if v.get("passed") is True)
    all_passed = fast_passed == len(checks) and lean_static["passed"]
    return {
        "status": "PASS" if all_passed else "FAIL",
        "passed": all_passed,
        "max_abs_error": "0",
        "fast_checks_passed": fast_passed,
        "fast_checks_total": len(checks),
        "lean_static_audit": lean_static,
        "checks": checks,
        "wall_time_sec": round(time.perf_counter() - t0, 3),
        "scope": PRIMARY_SOURCE_SCOPE,
    }


def main() -> int:
    report = verify_all()
    print(json.dumps(report, indent=2, ensure_ascii=False))
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
