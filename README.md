# Fault-Tolerant Scalable Oversight: Exact Minimax Thresholds, Sycophancy Phase Transitions, and Complexity Boundaries in Prover-Verifier and Debate Games

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](lean-toolchain)
[![Mathlib4 v4.36.0](https://img.shields.io/badge/Mathlib4-v4.36.0-informational)](lake-manifest.json)
[![Kernel: 0 sorry | standard axioms](https://img.shields.io/badge/Kernel-0%20sorry%20%7C%20standard%20axioms-brightgreen)](scripts/check_axioms.lean)
[![Palomar Challenge: 270 lines (Mathlib-only)](https://img.shields.io/badge/Palomar%20Challenge-270%20lines%20(Mathlib--only)-blueviolet)](Challenge.lean)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25069274.svg)](https://doi.org/10.5281/zenodo.25069274)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

> **Fault-Tolerant Scalable Oversight: Exact Minimax Thresholds, Sycophancy Phase Transitions, and Complexity Boundaries in Prover-Verifier and Debate Games**
> Yoon-Jong Lee (2026) — Standalone original study extending Brown-Cohen–Irving–Piliouras (ICML 2024, [`arXiv:2311.14125v1`](https://arxiv.org/abs/2311.14125)), Brown-Cohen–Irving–Marshall–Newman–Piliouras–Szegedy ([`arXiv:2602.08630v1`](https://arxiv.org/abs/2602.08630)), and Li–Xun–Chen–Brown-Cohen ([`arXiv:2610.02557v1`](https://arxiv.org/abs/2610.02557)).

- **Palomar Entry Surface (`palomar` branch):** [`Challenge.lean`](Challenge.lean) (`270` lines, `7` explicit Mathlib-only imports, `14` purely original compared theorems) · [`Solution.lean`](Solution.lean) · [`comparator.json`](comparator.json) · [`formalization.yaml`](formalization.yaml)
- **Full Repository Development:** `11` acyclic Lean 4.36.0 `module` files in [`FaultTolerantOversight/`](FaultTolerantOversight/) (`FaultTolerantOversight/Statement.lean` + `Master.lean`, `0` `sorry`, `0` custom axioms, `0` `native_decide`), standalone audit scripts (`scripts/check_axioms.lean`, `scripts/specification_checks.lean`), pure-stdlib exact rational verifier (`verify/`), and full manuscript ([`paper/Main.tex`](paper/Main.tex) / [`paper/Main.pdf`](paper/Main.pdf)).
- **Archival Release (`main` / `v1.0.0`, preserved immutable):** Zenodo Concept DOI [`10.5281/zenodo.25069274`](https://doi.org/10.5281/zenodo.25069274) · Version DOI `v1.0.0` [`10.5281/zenodo.25069275`](https://doi.org/10.5281/zenodo.25069275).

---

## 1. Research Motivation, Literature Context & Audience

Theoretical scalable oversight asks when a resource-bounded human verifier can reliably judge complex claims made by stronger competing AI provers using only a few spot-checks of the underlying evidence. Prior theoretical analyses assumed either a **noiseless** or **i.i.d. stochastic** spot-check oracle:

1. **Brown-Cohen, Irving, and Piliouras (ICML 2024, `arXiv:2311.14125v1`):** Introduced Doubly-Efficient Debate over deterministic and i.i.d. stochastic human oracles and explicitly posed in Section 8 the open problem of handling non-i.i.d. **"errors on an arbitrary subset of limited size"** (where repeating the same question does not wash out systematic human blind spots).
2. **Brown-Cohen, Irving, Marshall, Newman, Piliouras, and Szegedy (`arXiv:2602.08630v1`):** Introduced Debate Query Complexity (`DQC`) under a noiseless oracle and posed the Section 6 human-value oracle budget problem.
3. **Li, Xun, Chen, and Brown-Cohen (`arXiv:2610.02557v1`):** Characterized instance-optimal perfect-oracle (`k = 0`) debate and prover-verifier games via fractional block sensitivity $\mathrm{fbs}_z(f)$ (Definitions 3.3–3.4) and explicitly posed relaxing the perfect-oracle assumption in Section 6.

This study introduces a minimal 3-parameter extension $(q, k, \gamma)$ — query budget $q$, **persistent adversarial blind-spot set** $S \subseteq [n]$ with $|S| \le k$ (immune to repeated querying), and per-query **gold-oracle escalation probability** $\gamma \in [0, 1]$ — and establishes sharp minimax, game-theoretic, and combinatorial laws of direct interest to researchers in **computational complexity (`cs.CC`)**, **algorithmic game theory (`cs.GT`)**, **combinatorial optimization (`90C05`)**, and **formal scalable AI oversight (`cs.AI`)**. No prior Lean formalization of fault-tolerant scalable oversight is known.

---

## 2. Palomar Compared Theorems (`Challenge.lean` & `comparator.json`)

To keep the trusted human-audit surface concise (`270` lines, `< 22 KiB`, `7` explicit Mathlib-only imports) and strictly original, [`Challenge.lean`](Challenge.lean) and [`comparator.json`](comparator.json) expose **14 purely original headline declarations** spanning three main theorem families, re-exported and proved verbatim by [`Solution.lean`](Solution.lean):

| # | Compared Declaration (`FaultTolerantOversight.*`) | Result Family & Exact Statement | Proving Module |
| :-: | :--- | :--- | :--- |
| 1 | `fbs_weak_duality` | **Generalized `fbs_k` Weak Farkas Duality:** Over arbitrary nonempty block families $\mathcal{B} \subseteq 2^{[n]}$ ($n > 0, k \ge 0, \gamma \in [0, 1]$), every feasible primal $(p, r)$ and dual $(\mu, \alpha, \beta)$ satisfy $\mathrm{fbsPrimalObj}(p, r) \le \mathrm{fbsDualObj}(\mu, \alpha, \beta)$ | `KyFanLP.lean` |
| 2 | `fbs_strong_duality` | **Generalized `fbs_k` Strong Farkas Duality (Main Thm 1b):** Exact minimax attainment $\mathrm{fbsPrimalObj}(p^*, r^*) = \mathrm{fbsDualObj}(\mu^*, \alpha^*, \beta^*)$ over arbitrary nonempty $\mathcal{B}$, $n > 0$, $k \ge 0$, and $\gamma \in [0, 1]$ | `KyFanLP.lean` |
| 3 | `lifted_fbs_lp_equiv` | **Exact $O(|\mathcal{B}| n)$ Lifted LP Linearization (Main Thm 4a):** Eliminates exponential $\sum_{j=0}^k \binom{n}{j}$ blind-spot constraints via Ky-Fan / Trimmed-Sum epigraph variables with exact optimum equality over arbitrary nonempty $\mathcal{B}$ | `KyFanLP.lean` |
| 4 | `eom_dominance_reductions` | **Judge-Aware `EOM` Dominance Reductions (Main Thm 2a):** Deleting Prover-1 flips outside $S$ ($A_1 \mapsto A_1 \cap S$) and shrinking oversized Prover-0 blocks ($|B| \ge d \mapsto |B'| = d$) unconditionally dominate | `SycophancyPhase.lean` |
| 5 | `eom_sym_reduction_both` | **Exact Two-Sided $\mathrm{Sym}(S)$ Orbit Averaging (Main Thm 2a):** Both Prover-1 and Prover-0 uniform orbit averages of `eomLoss` collapse exactly to the $(k + 1) \times (k + 1)$ matrix `eomSymMatrix d k q γ j t` (for $d + k \le n$) | `SycophancyPhase.lean` |
| 6 | `eom_region1_zero` | **EOM Regime I ($\gamma = 0, q \ge 1$) Full Sycophancy 0-Loss (Main Thm 2a):** At zero escalation, full sycophancy ($j = k$) achieves exact $0$ loss against every $t \le k$ | `SycophancyPhase.lean` |
| 7 | `eom_region2_braess` | **EOM Regime II ($1 \le q \le 2k, \gamma \in (0, 1)$) Universal Braess Paradox (Main Thm 2a):** Adding positive interior escalation strictly forces positive loss $\ge \varepsilon > 0$ against the uniform $\frac{1}{2}(t=0) + \frac{1}{2}(t=k)$ Prover-0 mixture | `SycophancyPhase.lean` |
| 8 | `eom_region3_snapback` | **EOM Regime III ($q \ge 2k + 1, \gamma \in (0, 1)$) Discontinuous Snap-Back (Main Thm 2a):** Pure honesty ($j = 0$) achieves $0$ loss against every $t \le k$, while every bluff $j \ge 1$ incurs strictly positive loss against column $t = 0$ ($\ge \frac{q_{\mathrm{eff}}}{d+j}\gamma(1-\gamma)^{q_{\mathrm{eff}}-1} > 0$, lower-bounding worst-case loss over $t$; note e.g. at $j = t = k$ loss is $0$) | `SycophancyPhase.lean` |
| 9 | `eom_q1_braess_floor_and_gammaW` | **Universal $q = 1$ Extremal Floor & $L_{\mathrm{ext}}$ Maximizer (Main Thm 2b):** Closed-form floor $L_{\mathrm{ext}}(d, k, \gamma) = \frac{\gamma(1-\gamma)k}{\gamma d + (1-\gamma)(d+k)} > 0$; against the $(1 - q_{\mathrm{cov}}, q_{\mathrm{cov}})$ mixture of columns $0$ and $k$ ($q_{\mathrm{cov}} = \frac{\gamma d}{\gamma d + (1-\gamma)(d+k)}$), every $j$ incurs loss $\ge L_{\mathrm{ext}}$ and every interior $1 \le j < k$ strictly exceeds $L_{\mathrm{ext}}$; $\gamma_W = \frac{\sqrt{d+k}}{\sqrt{d+k}+\sqrt{d}} \in (\frac{1}{2}, 1)$ maximizes $L_{\mathrm{ext}}(d, k, \gamma)$ (coinciding with the $q = 1$ equilibrium maximizer for $k = 1$ via `eom_k1_exact_saddle`) | `SycophancyPhase.lean` |
| 10 | `eom_k1_exact_saddle` | **Exact $k = 1, q = 1$ Bang-Bang Saddle (Main Thm 2b):** Explicit $2 \times 2$ mixed Nash equilibrium at value $L_{\mathrm{ext}}(d, 1, \gamma)$ for all $d \ge 3, \gamma \in (0, 1)$ | `SycophancyPhase.lean` |
| 11 | `main_thm_2c_sycophancy_k2` | **Universal $k \ge 2$ Anti-Bang-Bang & Exact $k = 2$ 3-Subregime Nash (Main Thm 2c):** For all $k \ge 2$ and interior $1 \le t < k$, the specific $\{0, k\}$ mixture placing honesty probability $p_H = \frac{\gamma d}{\gamma d + (1-\gamma)(d+k)}$ on $j = 0$ and $1 - p_H$ on $j = k$ incurs exact loss $L_{\mathrm{ext}}(d, k, \gamma)\bigl(1 + \frac{2t(k-t)}{k(d+k-2t)}\bigr) > L_{\mathrm{ext}}(d, k, \gamma)$; for $k = 2, d \ge 5$, exact rational Nash value `k2LossStar d γ` $> L_{\mathrm{ext}}$ across $(0, \frac{1}{d}]$ (mandatory $p'_0 = 0$), $(\frac{1}{d}, \frac{d}{d+1})$ (full support), and $[\frac{d}{d+1}, 1)$ (mandatory $p'_1 = 0$ for $\gamma > \frac{d}{d+1}$) | `SycophancyK2.lean` |
| 12 | `allocation_zero_error_kyFan_and_breadth` | **Ky-Fan 0-Error Allocation Law (Main Thm 3a):** Query allocation $a : \mathrm{Fin}\,d \to \mathbb{N}$ ($\sum a_i = q$) achieves 0 error against all $|S| \le k$ iff $2\|a\|_{(k)} \le q - 1$, forcing pure breadth ($a_i \le 1$) uniquely at $q = 2k + 1$ | `CondorcetBreadth.lean` |
| 13 | `errBreadth_parity_plateau` | **Hypergeometric Parity Plateau (Main Thm 3a):** Exact finite-population identity $\mathrm{err}_{\mathrm{breadth}}(d, k, 2r) = \mathrm{err}_{\mathrm{breadth}}(d, k, 2r - 1)$ for all $r \ge 1, 2r \le d, k \le d$ | `CondorcetBreadth.lean` |
| 14 | `errBreadth_condorcet_step` | **Hypergeometric Condorcet Step (Main Thm 3a):** Exact without-replacement difference $\mathrm{err}_{\mathrm{breadth}}(d, k, 2r - 1) - \mathrm{err}_{\mathrm{breadth}}(d, k, 2r + 1) = \frac{r \binom{k}{r} \binom{d-k}{r}}{\binom{d}{2r-1}(d-2r+1)(d-2r)} (d - 2k)$ | `CondorcetBreadth.lean` |

### Additional Results in the Full Repository (Outside `comparator.json`)

The same Lean 4.36.0 repository (`FaultTolerantOversight/Statement.lean` + `Master.lean`, audited by `scripts/check_axioms.lean`, `scripts/specification_checks.lean`, and `leanchecker`) additionally proves results kept outside this 14-theorem `Challenge.lean` selection:
- **Zero-fault calibration baseline (`fbs_k0_recovery`, `KyFanLP.lean`):** Proves the finite-game primal-dual optimum equality $\max_p \min_{B \in \mathcal{B}} p(B) = \min_\mu \max_i \sum_{B \ni i} \mu_B$ and its recovery by `fbsPrimalObj` at $k = 0$ on the full Lean domain of arbitrary nonempty $\mathcal{B}$ (note: if $\emptyset \in \mathcal{B}$, the finite-game value is $0$ and standard fractional hitting constraints are infeasible; for a nonempty family $\mathcal{B} = \mathcal{S}_z(f)$ of genuine sensitive blocks—each nonempty because $f(z \oplus \emptyset) = f(z)$—the common optimum equals $1 / \mathrm{fbs}_z(f)$ matching `arXiv:2610.02557v1` Def. 3.3–3.4).
- **Protocol-level & complexity results:** Adaptive `OracleTree` / `DebateProtocol` coupling impossibility ($d \le 2k, \gamma = 0$), feasibility dichotomy, exact 1-query Debate minimax $\max(\gamma, 1 - (1-\gamma)\frac{2k}{d})$, monotone 3-CNF Hub `VoSA` / `VoD` separations, and adaptive $q$-query PVG lower bound (`MinimaxCore.lean`, `HubSeparation.lean`); universal adaptive breadth optimality and 2-round fixed-`concat4Bits` deterministic `FT-DQC` circuit protocol with matching $q \ge 2k + 1$ lower bound (`CondorcetBreadth.lean`, `FTDQC.lean`); monotone 2-CNF vertex-cover combinatorial equivalences (`¬ HasVertexCover G (2k)`, `G ⊔ K_2` padding, fixed-$k=1$ jump) and bipartite König duality $\tau(G) = \nu(G)$ (`GraphComplexity.lean`), plus five concrete kernel witnesses `NV1`–`NV5` (`NonVacuity.lean`).

---

## 3. Informal Proof Architecture (Compared Declarations)

All 14 compared theorems are proved purely in the Lean 4.36.0 kernel from Mathlib4 `v4.36.0` using only standard axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero `native_decide`, and zero external compute certificates:

1. **`FaultTolerantOversight/KyFanLP.lean` (`fbs_weak_duality`, `fbs_strong_duality`, `lifted_fbs_lp_equiv`):**
   - Establishes exact variational attainment for `kyFanNorm k r` and `trimSum k r B` by selecting maximizing/minimizing subsets of size at most $k$ (`kyFanNorm_variational_attained`, `trimSum_variational_attained`).
   - Proves `fbs_weak_duality` via those variational characterizations and finite-sum inequalities; proves finite-family compact-convex von Neumann minimax (`compact_convex_finset_minimax`) using Mathlib's `geometric_hahn_banach_compact_closed` and applies it to the compact convex polytope of feasible $(p, r)$ pairs to obtain exact strong Farkas duality (`fbs_strong_duality`); and combines primal attainment from `fbs_strong_duality` with the variational characterizations to establish exact equivalence with the $O(|\mathcal{B}| n)$ lifted LP (`lifted_fbs_lp_equiv`).
2. **`FaultTolerantOversight/SycophancyPhase.lean` (`eom_dominance_reductions` through `eom_k1_exact_saddle`):**
   - **Dominance (`eom_dominance_reductions`):** First proves local subset-level monotonicity (`eomSubsetLoss_insert_le_insert` for single-element replacement and `eomSubsetLoss_insert_pureWin_le` for 1-element pure-win insertion). To lift this to expected loss `eomLossOn` when the disagreement set changes from $D$ to $\mathrm{insert}\; x\; D$ (which also changes the uniform sampling distribution), `eomLossOn_insert_pureWin` splits into two cases:
     - when $q \le |D|$ (sample size stays fixed at $q_{\mathrm{eff}} = q$), splitting $(\mathrm{insert}\; x\; D).\mathrm{powersetCard}\; q$ via Pascal's identity and double-counting replacements $(|D| + 1 - q) \sum_{|R|=q-1} L(\mathrm{insert}\; x\; R) \le q \sum_{|Q|=q} L(Q)$;
     - when $q > |D|$ (the query budget covers the entire disagreement set, so $q_{\mathrm{eff}} = |D|$ on $D$ and $|D| + 1$ on $\mathrm{insert}\; x\; D$), reducing each expectation to a singleton full-set evaluation and applying direct 1-element insertion `eomSubsetLoss_insert_pureWin_le`.
     Duality (`eomLossOn_insert_pureLoss`) is then obtained at the `eomLossOn` level via predicate negation (`eomLossOn_not`) combined with `eomLossOn_insert_pureWin`. Iterated induction over elements outside $S$ yields outside-$S$ flip deletion ($A_1 \mapsto A_1 \cap S$) and oversized-block shrinking ($|B'| = d$).
   - **Symmetry reduction (`eom_sym_reduction_both`):** Decomposes `eomLoss` by the 3-type partition $(a, b, c)$ into `eomCellLoss` and averages over uniform $\mathrm{Sym}(S)$ orbits on both sides, yielding `eomSymMatrix d k q γ j t`.
   - **Three EOM regimes & $q = 1$ analysis:**
     - **Regime I (`eom_region1_zero`):** Direct evaluation at $j = k, \gamma = 0$: only the $r = t$ overlap survives ($\binom{k-t}{k-r} = 0$ for $r < t$), giving $b = 0$ (so only $q_b = 0$ survives, where `eomBaseLoss` is $0$) while all $g_c \ge 1$ gold terms vanish at $\gamma = 0$.
     - **Regime II (`eom_region2_braess`):** Bounds every row $j$ against $\frac{1}{2}(t=0) + \frac{1}{2}(t=k)$. For $j \ge 1$, positivity comes from column $t = 0$ via `eomSymMatrix_col0_lower`. For the honest row $j = 0$ against column $t = k$, `eomSymMatrix_row0_colk_pos` retains the single no-escalation sample cell $q_{b0} = \min(q, k), q_c = 0$ weighted by $(1 - \gamma)^q$: for $q < 2k$ this gives a strict corrupted majority ($\mathrm{loss} = 1$), while at the included endpoint $q = 2k$ (where $q_{b0} = k$ and $q_a = k$, so strict corrupted majority is impossible) it produces an exact tie with no gold escalation (`eomBaseLoss k k 0 = 1/2`), giving $\mathrm{eomBaseLoss}(q_{b0}, q - q_{b0}, 0) \ge 1/2 > 0$ throughout $1 \le q \le 2k$.
     - **Regime III (`eom_region3_snapback`):** For $j = 0$ and $q \ge 2k + 1$, every sampled subset has strictly fewer than $q_{\mathrm{eff}}/2$ corrupted votes ($q_b \le t \le k$), giving exact $0$ loss against every $t \le k$. For $j \ge 1$ against column $t = 0$, `eomSymMatrix_col0_lower` retains the event in which exactly one sampled coordinate is gold-escalated and that coordinate is any of the $j$ bluffs ($g_c = 1, g_{ab} = 0$): summing over all $j$ bluff choices via Vandermonde ($\sum q_c \binom{d}{q_{\mathrm{eff}}-q_c}\binom{j}{q_c} = j \binom{d+j-1}{q_{\mathrm{eff}}-1}$) yields exact contribution $j \cdot \frac{q_{\mathrm{eff}}}{d+j} \gamma (1-\gamma)^{q_{\mathrm{eff}}-1}$, and applying $j \ge 1$ gives the displayed lower bound $\frac{q_{\mathrm{eff}}}{d+j}\gamma(1-\gamma)^{q_{\mathrm{eff}}-1} > 0$.
     - **$q = 1$ floor, $\gamma_W$, and $k = 1$ saddle:** Closed-form evaluation `eomCellLoss_one` and rational algebra / square-root inequality prove `eom_q1_braess_floor_and_gammaW` and `eom_k1_exact_saddle`.
3. **`FaultTolerantOversight/SycophancyK2.lean` (`main_thm_2c_sycophancy_k2`):**
   - Evaluates the exact $q = 1$ payoff of the specific $\{0, k\}$ mixture with honesty probability $p_H = \frac{\gamma d}{\gamma d + (1-\gamma)(d+k)}$ at each interior column $1 \le t < k$ to derive the closed-form factor $1 + \frac{2t(k-t)}{k(d+k-2t)} > 1$.
   - Constructs explicit closed-form piecewise-rational primal and dual probability distributions $(p, q)$ on $\mathrm{Fin}\,3$ across Subregimes A ($\gamma \le 1/d$), B ($1/d < \gamma < d/(d+1)$), and C ($\gamma \ge d/(d+1)$), verifying saddle inequalities and strict complementary slackness forcing $p'_0 = 0$ in A and $p'_1 = 0$ for $\gamma > d/(d+1)$ across every optimal strategy $p'$.
4. **`FaultTolerantOversight/CondorcetBreadth.lean` (`allocation_zero_error_kyFan_and_breadth`, `errBreadth_parity_plateau`, `errBreadth_condorcet_step`):**
   - Proves the Ky-Fan allocation characterization and $q = 2k + 1$ pure-breadth uniqueness directly from `kyFanNorm` and finite-sum / pigeonhole bounds.
   - Derives a unified 1-step without-replacement hypergeometric recurrence relating $q$-draw and $(q+1)$-draw majority events, yielding both the exact even-step Parity Plateau cancellation (`errBreadth_parity_plateau`) and the exact odd-step Condorcet difference identity proportional to $d - 2k$ (`errBreadth_condorcet_step`).

---

## 4. Scope Boundaries, Open Problems & Verification Commands

- **Explicit Modeling Boundaries (see also [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) §5):**
  1. The judge-aware sycophancy theorems fix the verifier to Expert-Override Majority (`EOM`, $q_{\mathrm{eff}} = \min(q, |D|)$, symmetric tie $1/2$) on symmetric distance-$d$ independent-coordinate instances ($|S| = k$) rather than optimizing over arbitrary Stackelberg verifier commitments.
  2. `comparator.json` covers three EOM regimes ($\gamma = 0$; $1 \le q \le 2k, \gamma \in (0, 1)$; $q \ge 2k + 1, \gamma \in (0, 1)$); full escalation ($\gamma = 1$) is not formalized as a separate EOM theorem. `eom_region1_zero` holds for all $q \ge 1$ at $\gamma = 0$, and in `eom_region3_snapback` the explicit positive lower bound for $j \ge 1$ is against column $t = 0$.
  3. In `eom_q1_braess_floor_and_gammaW`, strict interior exceedance compares against $L_{\mathrm{ext}}$ under the $(1 - q_{\mathrm{cov}}, q_{\mathrm{cov}})$ mixture of columns $0$ and $k$ (not columnwise dominance against arbitrary $t$), and $\gamma_W$ maximizes $L_{\mathrm{ext}}(d, k, \gamma)$ (coinciding with the $q = 1$ equilibrium maximizer at $k = 1$ via `eom_k1_exact_saddle`, whereas for $k = 2, d = 5$ the exact equilibrium `k2LossStar` is still increasing at $\gamma_W$).
  4. `fbs_weak_duality`, `fbs_strong_duality`, and `lifted_fbs_lp_equiv` hold on arbitrary nonempty block families $\mathcal{B}$ (if $\emptyset \in \mathcal{B}$, the finite-game value is $0$); the reciprocal fractional block sensitivity interpretation applies to nonempty families of genuine nonempty sensitive blocks.
  5. **Four Open Problems Preserved:** closed-form equilibria for arbitrary $k \ge 3$ and Stackelberg-optimal judge-aware verifiers; tight recursive depth-$d$ tree composition of `fbs_k`; computationally bounded provers under persistent blind spots; and continuous/correlated bias channels beyond $|S| \le k$.

```bash
# 1. Fetch prebuilt Mathlib4 v4.36.0 cache and build FaultTolerantOversight, Challenge, and Solution
lake exe cache get
lake build

# 2. Run fail-closed Tier 0/1a/1b/2/3 axiom & isolation audit and specification sanity checks
lake env lean scripts/check_axioms.lean
lake env lean scripts/specification_checks.lean

# 3. Run pure-stdlib exact Python verification suite (max_abs_error = 0)
PYTHONDONTWRITEBYTECODE=1 pytest verify/test_verify.py -v
```

---

## 5. AI-Assistance Disclosure, License & Contact

Proof exploration, Lean 4 formalization, pure-stdlib exact rational verification (`verify/verify_fault_tolerant_oversight.py`), and manuscript drafting were predominantly AI-assisted using Google Antigravity (Gemini) under the direction of the sole human author and responsible maintainer, Yoon-Jong Lee, who directed problem selection, canonical-anchor fidelity auditing against `arXiv:2311.14125v1`, `arXiv:2602.08630v1`, and `arXiv:2610.02557v1`, `Challenge.lean` statement curation, and boundary preservation. Preliminary exploratory rational LP and symbolic helpers were used solely for candidate hypothesis search prior to exact verification and are not shipped as proof evidence.

Released under the [MIT License](LICENSE). Contact: kpclee22@gmail.com | ORCID: https://orcid.org/0009-0003-8085-8815
