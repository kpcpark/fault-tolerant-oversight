# Human Specification Review Guide (`REVIEW_GUIDE.md`)

This guide maps every mathematical definition, parameter, side condition, and headline theorem
of the accompanying standalone original manuscript (`paper/Main.tex`) — conservatively extending
three canonical anchors:

> - **A1:** Jonah Brown-Cohen, Geoffrey Irving, and Georgios Piliouras, *Scalable AI Safety via Doubly-Efficient Debate*, ICML 2024 ([`arXiv:2311.14125v1`](https://arxiv.org/abs/2311.14125), Section 8 open problem on bounded-subset oracle errors and Section 4.2 human-judgment modeling).
> - **A2:** Jonah Brown-Cohen, Geoffrey Irving, Simon C. Marshall, Ilan Newman, Georgios Piliouras, and Mario Szegedy, *Debate is efficient with your time*, Feb 2026 ([`arXiv:2602.08630v1`](https://arxiv.org/abs/2602.08630), Definition 1, Theorems 6, 9, 13–14, and Section 6 human-value oracle budget).
> - **A3:** Jiawei Li, Zhiyang Xun, Lijie Chen, and Jonah Brown-Cohen, *How to Have a Sensitive Debate: An Instance-Optimal Protocol for AI Debate*, Oct 2026 ([`arXiv:2610.02557v1`](https://arxiv.org/abs/2610.02557), Definitions 3.3–3.4, Theorems 4.2, 5.1, 5.3, and Section 6 relaxing the perfect-oracle assumption).

one-to-one onto the **single proof-free Lean 4.36.0 specification file**
[`FaultTolerantOversight/Statement.lean`](FaultTolerantOversight/Statement.lean) (`649` lines, `44,821` bytes, `sha256: d62f30c192761d27...`, `10` explicit `Mathlib.*` `public import`s on lines `3–12`, `0` local imports, `0` user theorems/proofs). On this `palomar` branch (all Lean sources ported to Lean 4.36.0 `module` syntax), 11 purely original core analytical and game-theoretic theorems are additionally isolated in the concise Mathlib-only [`Challenge.lean`](Challenge.lean) (`245` lines, `19,281` bytes, `sha256: ac4a13693d31a8cc...`) paired with [`Solution.lean`](Solution.lean) and [`comparator.json`](comparator.json) for Palomar Registry verification (`main` / `v1.0.0` remains untouched; the `k = 0` calibration baseline `fbs_k0_recovery` and companion protocol/Condorcet modules remain in `FaultTolerantOversight/` outside `comparator.json`).

A human referee does **not** need to read the `10,324` lines of downstream proofs across the other 10 modules to trust logical validity: once the definitions and `: Prop` statements in `FaultTolerantOversight/Statement.lean` (or the 11 purely original core declarations in `Challenge.lean`) are accepted as faithful to the FT-OVERSIGHT model and anchors A1/A2/A3, the Lean 4.36.0 kernel, `lake comparator` (plus `con-ron` and `NanoDa` replays via Palomar's protected verifier / local replay), `scripts/check_axioms.lean`, `scripts/specification_checks.lean`, and sequential `lake env leanchecker -v` replay establish every theorem from the standard axioms `{propext, Classical.choice, Quot.sound}` alone.

---

## 1. Quick-Reference Audit Commands

```bash
# 1. Fetch prebuilt Mathlib4 v4.36.0 cache (no Mathlib source compilation)
lake exe cache get

# 2. Build all 11 acyclic declaration modules, thin root barrel, Challenge, and Solution
lake build

# 3. Fail-closed Tier 0 (Statement .olean isolation), Tier 1a/1b (60 computable defs),
#    Tier 2 (78 principal theorems across 10 proof modules), Tier 3 (12-file source guard)
lake env lean scripts/check_axioms.lean

# 4. Machine-checked specification sanity & edge-case checks
lake env lean scripts/specification_checks.lean

# 5. Independent sequential kernel replay (all 11 declaration modules; thin barrel excluded)
for mod in Statement KyFanLP MinimaxCore HubSeparation SycophancyPhase \
           SycophancyK2 CondorcetBreadth FTDQC GraphComplexity NonVacuity Master; do
  lake env leanchecker -v "FaultTolerantOversight.$mod"
done

# 6. Pure-stdlib exact Python verification suite (max_abs_error = 0)
PYTHONDONTWRITEBYTECODE=1 pytest verify/test_verify.py -v
```

---

## 2. Compact Notation Table (Aligned with `paper/Main.tex`)

| Symbol | Lean Identifier (`Statement.lean`) | Meaning & Domain |
| :--- | :--- | :--- |
| $`x \oplus S,\; d_H(u, v)`$ | `BitVecN`, `xorSet`, `disagreeSet`, `hammingDist` (`L34–L37`) | Bitstring $`x \in \{0,1\}^n`$, coordinate flip on $`S \subseteq [n]`$, disagreement set, Hamming distance |
| $`(\mathcal{D}_0, \mathcal{D}_1),\; \mathcal{S}_z(f)`$ | `PromisePair`, `.Valid`, `.HasExactSep`, `sensitiveBlocks`, `instancePromise` (`L39–L51`) | Disjoint nonempty promise pair with min distance $`d`$; sensitive blocks at $`z`$ (`A3 Thm. 5.3` when $`\mathcal{D}_1=\{z\}`$) |
| $`T,\; \mathrm{acc}(T; \gamma, x, S)`$ | `OracleTree`, `.Valid`, `.Deterministic`, `.queryDepth`, `.maxDistinctQueries`, `.accProb` (`L54–L108`) | Adaptive randomized $`(k, \gamma)`$ blind-spot verifier tree (`WType`); escalation rate $`\gamma \in [0,1]`$ |
| $`\Pi = (V, P_1, P_0)`$ | `DebateProtocol`, `.Valid`, `.ValidDet`, `debateAccProb`, `DebateAchievesGap` (`L110–L161`) | Judge-unaware $`R`$-round 2-prover debate with post-transcript adaptive oracle tree $`V`$ |
| $`\|r\|_{(k)},\; \mathrm{Trim}_k(r, B)`$ | `powersetLe`, `kyFanNorm`, `trimSum`, `fbsPrimalObj`, `fbsDualObj` (`L165–L184`) | Ky-Fan $`k`$-norm, $`k`$-trimmed block sum, primal/dual 1-query PVG `fbs_k` minimax objectives |
| $`f_m(x)`$ | `LiftedFBSLPFeasible`, `liftedFBSLPObj`, `hubCNF` (`L185–L195`) | $`O(Mn)`$ lifted LP and monotone 3-CNF Hub $`\bigwedge_{j=1}^m (x_0 \lor x_{2j-1} \lor x_{2j})`$ ($`n=2m+1`$) |
| $`L_{\mathrm{EOM}},\; M^{(q)}_{j,t},\; L_{\mathrm{ext}},\; L^*_{k=2}`$ | `eomConfigLoss`, `eomLoss`, `eomCellLoss`, `eomSymMatrix`, `lExt`, `k2LossStar` (`L199–L233`) | Judge-aware `EOM` loss ($`q_{\mathrm{eff}} = \min(q, \lvert D \rvert)`$, symmetric tie `1/2`), $`(k+1)\times(k+1)`$ matrix, $`q=1`$ floor, $`k=2`$ 3-regime value |
| $`\mathrm{err}_{\mathrm{breadth}}(d, k, q)`$ | `errBreadth` (`L237–L241`) | Hypergeometric majority error on $`q`$ distinct draws from $`d`$ bits with $`k`$ blind spots (tie $`1/2`$) |
| $`C(n, s),\; \mathrm{FT\text{-}DQC}`$ | `FanIn2Circuit`, `.Acyclic`, `evalCircuit`, `CircuitRobust`, `BitQueryTree`, `concat4Bits`, `FTDQCProtocol` (`L243–L320`) | Acyclic fan-in-2 circuit, $`(2k+1)`$-robustness, deterministic bit-query tree, fixed raw concatenation `(m1 \|\| m0 \|\| r1 \|\| r0)` |
| $`f_G,\; \tau(G),\; \nu(G)`$ | `GraphHasEdge`, `graph2CNF`, `IsVertexCover`, `HasVertexCover`, `padDisjointEdgeAdj`, `IsMatching`, `IsBipartite` (`L322–L333`) | Monotone 2-CNF graph claim ($`E \ne \emptyset`$), vertex cover, $`G \sqcup K_2`$ padding, matching, bipartiteness |

---

## 3. Three-Column Boundary Sheet (Anchors A1/A2/A3 & Manuscript ↔ Lean 4 ↔ Exact Side Conditions)

| Mathematical Concept / Anchor Ref | Lean Identifier (`Module:Line`) | Exact Inequality / Side Condition / Boundary |
| :--- | :--- | :--- |
| Base claim, blocks & blind-spot oracle (`A1 Def. 4.1`, `A2 §2`, `A3 Def. 3.3, Thm. 5.3`) | `PromisePair`, `OracleTree`, `DebateProtocol`, `PVGAchievesGap`, `DebateAchievesGap` (`Statement.lean:39–161`) | $`\mathcal{D}_0, \mathcal{D}_1`$ nonempty disjoint; $`\lvert S \rvert \le k`$; escalation $`\gamma \in [0,1]`$ revealed to verifier; judge-unaware honest provers depend only on $`x`$ |
| **Foundation (`FoundationSpec`)** (`A3 Def. 3.3–3.4` $`k=0`$, König 1931) | `FoundationSpec` (`Statement.lean:339–355`; `Master.lean:57`; `KyFanLP.lean:928`; `GraphComplexity.lean:442`) | **(i)** $`n>0, \mathcal{B}\ne\emptyset, \gamma\in[0,1]`$: finite-game equality $`\mathrm{fbsPrimalObj}(k=0) = \max_p \min_B p(B) = \min_\mu \max_i \sum_{B\ni i}\mu_B`$ (equals $`0`$ if $`\emptyset \in \mathcal{B}`$; equals $`1/\mathrm{fbs}_z(f)`$ on nonempty families of genuine nonempty sensitive blocks); **(ii)** bipartite $`G \implies \tau(G)=\nu(G)`$ |
| **Main Thm 1(a)** (Coupling impossibility, dichotomy & uniform floor) | `MainTheorem1Spec` (`Statement.lean:364–379`; `MinimaxCore.lean:179,207,809,862`) | $`d \le 2k, \gamma = 0 \implies \Delta \le 0`$ for arbitrary $`R, \mathrm{Msg}, q`$; $`\Delta_1^{\mathrm{PVG,*}} > 0 \iff \Delta_1^{\mathrm{Deb,*}} > 0 \iff d_z \ge 2k+1`$; uniform floor $`\frac{d_z - 2k}{n}`$ |
| **Main Thm 1(b)** (1-query Debate minimax & PVG `fbs_k` Farkas duality) | `MainTheorem1Spec` (`Statement.lean:381–402`; `MinimaxCore.lean:779`; `KyFanLP.lean:565,1398`) | Debate ($`d \ge 1, \gamma \in [0,1]`$, symmetric `c_abs = 1/2`): $`\Delta_1^{\mathrm{Deb,*}} = \max(\gamma, 1 - (1-\gamma)\frac{2k}{d})`$; PVG ($`n>0, \mathcal{B}\ne\emptyset$`): exact primal-dual equality `fbsPrimalObj = fbsDualObj` |
| **Main Thm 1(c)** (Hub $`f_m`$ separation, `VoSA`, `VoD` & adaptive PVG LB) | `MainTheorem1Spec` (`Statement.lean:404–426`; `HubSeparation.lean:927,989`) | $`\forall m \ge 1, \gamma \in [0,1]`$: $`k=0 \implies 1`$; $`k=1`$: `vOpt` $= \max(\frac{1+2\gamma}{2m+1}, \gamma)$, `vNaive` $= \max(\frac{1+2\gamma}{2m+1}, 2\gamma-1)$, `vDeb` $= \frac{1+2\gamma}{3}$; at $`\gamma=1/2`$, `VoSA` $= 1$ ($`m=1`$) and $`\frac{2m+1}{4}`$ ($`m \ge 2`$); at $`\gamma=0`$, `VoD` $= \frac{2m+1}{3}$; adaptive $`q`$-query PVG $`\Delta \le \min(1, q/m)`$ |
| **Main Thm 2(a)** (Dominance, two-sided `Sym(S)` & three EOM regimes) | `MainTheorem2Spec` (`Statement.lean:433–459`; `SycophancyPhase.lean:475,1281,1382,1667,1702`) | $`\lvert S \rvert = k, d \ge 2k+1, d+k \le n, q \ge 1, \gamma \in [0,1]`$, $`q_{\mathrm{eff}} = \min(q, \lvert D \rvert)`$: outside $`S`$ flip deletion, oversized-block shrink to $`d`$, two-sided `Sym(S)` averaging to `eomSymMatrix`; Regime I ($`q \ge 1, \gamma=0$`): $`j=k`$ gives $`0`$ vs all $`t \le k`$; Regime II ($`1\le q \le 2k, \gamma\in(0,1)`$): universal Braess $`\exists \varepsilon > 0`$; Regime III ($`q \ge 2k+1, \gamma\in(0,1)`$): $`j=0`$ gives $`0`$ vs all $`t \le k`$, while every $`j \ge 1`$ incurs $`\ge \frac{q_{\mathrm{eff}}}{d+j}\gamma(1-\gamma)^{q_{\mathrm{eff}}-1} > 0`$ against column $`t = 0`$ (full escalation $`\gamma = 1`$ is not a separate Lean theorem) |
| **Main Thm 2(b)** ($`q=1`$ floor $`L_{\mathrm{ext}}`$, block/`k=1` saddle & $`L_{\mathrm{ext}}`$ maximizer $`\gamma_W > 1/2`$) | `MainTheorem2Spec` (`Statement.lean:461–481`; `SycophancyPhase.lean:1789,1884,1909`) | $`L_{\mathrm{ext}}(d,k,\gamma) = \frac{\gamma(1-\gamma)k}{\gamma d + (1-\gamma)(d+k)} > 0`$ is strictly exceeded by every interior $`1 \le j < k`$ against the $`(1-q_{\mathrm{cov}}, q_{\mathrm{cov}})`$ mixture of columns $`0`$ and $`k`$; $`\gamma_W = \frac{\sqrt{d+k}}{\sqrt{d+k}+\sqrt{d}} \in (1/2, 1)`$ maximizes $`L_{\mathrm{ext}}`$ (matching the $`q=1`$ equilibrium maximizer at $`k=1`$, while `k2LossStar` at $`k=2, d=5`$ is still increasing at $`\gamma_W`$); exact $`2\times 2`$ saddle at $`k=1`$ and on block-module instances |
| **Main Thm 2(c)** ($`k \ge 2`$ Anti-Bang-Bang & exact $`k=2`$ 3-subregime Nash) | `MainTheorem2Spec` (`Statement.lean:483–497`; `SycophancyK2.lean:54,159,284,385,488`) | $`\forall k \ge 2, 1 \le t < k`$: the specific $`\{0,k\}`$ mixture with honesty probability $`p_H = \frac{\gamma d}{\gamma d + (1-\gamma)(d+k)}`$ has exact loss $`= L_{\mathrm{ext}}(1 + \frac{2t(k-t)}{k(d+k-2t)}) > L_{\mathrm{ext}}`$; for $`k=2, \forall d \ge 5, \gamma \in (0,1)`$: exact rational `k2LossStar d γ` $`> L_{\mathrm{ext}}`$, Subregime A ($`\gamma \le 1/d`$) mandatory $`p'_0 = 0`$, Subregime B ($`1/d < \gamma < d/(d+1)`$) full support $`p_0,p_1,p_2 > 0`$, Subregime C ($`\gamma \ge d/(d+1)`$) $`p_1 = 0`$ (mandatory $`p'_1 = 0`$ for $`\gamma > d/(d+1)`$) |
| **Main Thm 3(a)** (Allocation law, Hypergeometric Condorcet & breadth optimality) | `MainTheorem3Spec` (`Statement.lean:504–537`; `CondorcetBreadth.lean:33,259,347,450,1132,1649,1857,1911,1943`) | 0-error $`\iff 2\|a\|_{(k)} \le q-1`$ ($`q=2k+1 \iff \forall i, a_i \le 1`$); Parity Plateau ($`r \ge 1, 2r \le d, k \le d`$); Condorcet Step ($`2r+1 \le d`$) with factor $`(d-2k)`$; binomial unimodality; universal upper/lower $`1 - 2(1-\gamma)^q \mathrm{err}_{\mathrm{breadth}}(d,k,q)`$; strict distinct-coordinate dominance for odd $`3 \le q \le 2k+1, \gamma < 1`$; plateau break at $`\gamma \in (0,1)`$ |
| **Main Thm 3(b)** (2-round fixed-`concat4Bits` `FT-DQC` & $`q \ge 2k+1`$ LB) | `MainTheorem3Spec` (`Statement.lean:539–555`; `FTDQC.lean:267,988,1188`) | Acyclic $`(2k+1)`$-robust $`C(n,s)`$: fixed `concat4Bits` 2-round deterministic 0-error verifier using $`\le 2k+1`$ oracle queries (`0` on gate cheat) and $`\le 2(\mathrm{clog}_2 s + 5) + (2k+1)(\mathrm{clog}_2 n + 2)`$ transcript bits; matching adaptive deterministic LB $`q \ge 2k+1`$ for all nonempty $`(\mathcal{D}_0, \mathcal{D}_1)`$ |
| **Main Thm 4(a)** (Variational Ky-Fan/Trimmed-Sum & $`O(Mn)`$ lifted LP) | `MainTheorem4Spec` (`Statement.lean:563–583`; `KyFanLP.lean:47,60,132,149,890`) | $`\forall r \ge 0`$: exact attainment of $`\|r\|_{(k)} = \min(k\tau + \sum s_i)`$ and $`\mathrm{Trim}_k(r, B) = \max(\sum_{i\in B}\eta_i - k\sigma)`$; exact `liftedFBSLPObj = fbsPrimalObj` optimum equivalence |
| **Main Thm 4(b)** (Monotone 2-CNF graph combinatorial dichotomy) | `MainTheorem4Spec` (`Statement.lean:585–612`; `GraphComplexity.lean:57,122,204,268,569`) | `GraphHasEdge G` ($`\tau \ge 1`$): `sensitiveBlocks = IsVertexCover`, $`k=0`$ trivial (`1` / `1/2`), variable $`k \ge 1`$ $`\Delta > 0 \iff \neg\mathrm{HasVertexCover}(G, 2k)`$, padding $`G \sqcup K_2`$, fixed $`k=1`$ ($`t \ge 3`$) $`\Delta \ge 1 - 2/t \iff \neg\mathrm{HasVertexCover}(G, t-1)`$, bipartite König $`\tau = \nu`$ collapse |
| **Non-Vacuity (`NV1`–`NV5`)** | `NonVacuitySpec` (`Statement.lean:617–642`; `NonVacuity.lean:452`; `Master.lean:122`) | Hub $`m=1, 3`$ (`sep=3`), $`k=2, d=5`$ 3-subregimes (`43/1580, 9/98, 9/250`) & `q=5` snap-back, `errBreadth 5 1 (1,2,3)` & 24-gate 3-robust `Maj_7` (`35` bits), $`C_5, K_{1,2}, K_{3,3}`$, and $`C_5`$ 5-block `fbs = 2/5` |

---

## 4. Specification Sanity Checks (`SpecSanity`) & Implicit Conventions

Every check below is machine-checked in `FaultTolerantOversight/Master.lean` (`nonVacuitySpec`) or in [`scripts/specification_checks.lean`](scripts/specification_checks.lean) (run in CI).

### 4.1 Positive Examples & Negative Trap Counterexamples
- **Invalid promise pairs, trees, circuits, and graphs rejected (`scripts/specification_checks.lean` §1):** Empty $`\mathcal{D}_0`$ (`invalid_empty_D0`), overlapping $`\mathcal{D}_0 \cap \mathcal{D}_1 \ne \emptyset`$ (`invalid_non_disjoint_promise`), negative leaf probability `-1` (`invalid_negative_leaf_prob`), leaf probability `2 > 1` (`invalid_gt_one_leaf_prob`), non-deterministic leaf `1/2` (`invalid_nondet_half_leaf`), chance node under `Deterministic` (`invalid_det_chance_node`), self-looping cyclic gate (`invalid_cyclic_gate`), and edgeless graph `⊥` (`invalid_edgeless_graph`) are all formally refuted.
- **Positive structural & worked-example checks (`scripts/specification_checks.lean` §2–§3):** `hubCNF 1` separates `1^3` from `0^3`, `concat4Bits` preserves raw 4-block bit ordering, `errBreadth 5 1 (1, 2, 3) = (1/5, 1/5, 0)`, Hub $`f_3`$ achieves $`\gamma^*_3 = 1/5`$, `VoSA = 7/4` at $`\gamma = 1/2`$, `VoD = 7/3` at $`\gamma = 0`$, and `k2LossStar 5` strictly exceeds `lExt 5 2` across all three subregimes (`43/1580 > 9/340`, `9/98 > 1/12`, `9/250 > 9/260`).

### 4.2 Dual-Definition & Derived Equivalences
- Exact `k = 0` collapse: `fbsPrimalObj B_fam hB 0 γ p p = inf_B ∑_{i∈B} p_i = sup_i ∑_{B∋i} μ_B` on arbitrary nonempty `B_fam` (equals `0` if `∅ ∈ B_fam`, and equals `1 / fbs_z(f)` on nonempty families of genuine nonempty sensitive blocks matching `A3 Def. 3.3–3.4`; `KyFanLP.lean:928`, kept outside `comparator.json`).
- Exact `O(Mn)` lifted LP equivalence: `liftedFBSLPObj` optimum equals `fbsPrimalObj` optimum for all $`n > 0, \mathcal{B} \ne \emptyset, k \ge 0, \gamma \in [0,1]`$ (`KyFanLP.lean:890`).
- Exact two-sided `Sym(S)` reduction: both Prover-1 and Prover-0 uniform orbit averages of `eomLoss S A1 B q γ` equal `eomSymMatrix d k q γ j t` (`SycophancyPhase.lean:1281`).
- Exact 2-CNF vertex-cover characterization: `B ∈ sensitiveBlocks (graph2CNF G) 0^n ↔ IsVertexCover G B` and `HasVertexCover G m ↔ HasVertexCover (G ⊔ K_2) (m + 1)` (`GraphComplexity.lean:57,122`).

### 4.3 Canonical-Anchor Baseline Reproductions (`FoundationSpec`)
- **A3 fractional block sensitivity duality (`k = 0`, outside `comparator.json`):** Exact finite-game primal-dual equality `inf_B p(B) = sup_i ∑_{B∋i} μ_B` on arbitrary nonempty `B_fam`, matching `1 / fbs_z(f)` (`A3 Def. 3.3–3.4`) on nonempty families of genuine nonempty sensitive blocks (`KyFanLP.lean:928`).
- **König's theorem (1931) on bipartite graphs:** `IsBipartite G → HasMinVertexCoverSize G τ → HasMaxMatchingSize G ν → τ = ν`, proved from Mathlib's finite Hall marriage theorem (`GraphComplexity.lean:442`).

### 4.4 Condition Mutation Audit Table

| Dropped / Weakened Hypothesis | What Breaks (Concrete Counterexample / Failure) |
| :--- | :--- |
| Drop `0 < n` or `B_fam.Nonempty` in `MainTheorem1Spec (1b)` | Empty coordinate set or empty block family makes `sup'`/`inf'` undefined |
| Drop `d + k ≤ n` in `MainTheorem2Spec (2a)` | Outside $`S`$ complement `univ \ S` has size $`n - k < d`$, so disjoint block $`B_{\mathrm{disj}\,S}`$ of size $`d`$ does not exist |
| Drop symmetric tie-break `1/2` at $`q = 2k`$ in Region II | With P1-favorable tie-breaking at $`q = 2k`$, P1 could neutralize $`k`$ corrupted votes at $`q=2k`$ instead of losing strictly |
| Drop $`q_{\mathrm{eff}} = \min(q, \lvert D \rvert)`$ when $`\lvert D \rvert < q`$ | For $`d = 5, k = 2, A_1 = S, B \supseteq S`$, $`\lvert D \rvert = d - k = 3 < q = 5`$, making $`\binom{\lvert D \rvert}{q} = 0`$ without clamping |
| Drop `5 ≤ d` in `k2LossStar` ($`d < 5`$) | For $`k = 2`$, $`d \ge 2k + 1 = 5`$ is required for oversight feasibility above the $`d \le 2k`$ coupling barrier |
| Drop `GraphHasEdge G` in `MainTheorem4Spec (4b)` | An edgeless graph has $`\tau(G) = 0`$ and $`f_G(0^n) = \mathrm{true}`$, invalidating $`\mathcal{D}_0 \ne \emptyset`$ and introducing `2k/0` |
| Drop `3 ≤ t` in fixed $`k=1`$ quantitative jump (`t = 2`) | At $`t = 2`$, $`1 - 2/t = 0`$ is trivially attained on $`K_{1,2}`$ even though $`\mathrm{HasVertexCover}(K_{1,2}, 1)`$ holds (`NV4`) |

### 4.5 Implicit Conventions & Edge-Case Notes
1. **Indexing:** Coordinates are `0`-indexed via `Fin n`. For `hubCNF m` ($`n = 2m + 1`$), the hub coordinate is `0` and clause $`j \in \mathrm{Fin}\,m`$ is `(0, 2j + 1, 2j + 2)`.
2. **Two information regimes:** Judge-Unaware (`Main Theorems 1, 3, 4`) requires honest provers to depend only on $`x`$ (quantifying universally over all $`|S| \le k`$); Judge-Aware (`Main Theorem 2`) models provers knowing $`S`$ of exact size $`|S| = k`$ while the verifier applies fixed `EOM` without knowing $`S`$.
3. **Raw transcript layout (`concat4Bits`):** `FTDQCProtocol` fixes the 4-block raw bitstring concatenation `(m1 || m0 || r1 || r0)` in `Statement.lean:301–320` with zero preprocessing or encoding fields inside the `∃`-quantified structure.
4. **Effective sample size `q_eff`:** `eomLoss` and `eomCellLoss` clamp sample size to `qEff := min q |D|` so $`|D| \ge 1`$ always ensures $`\binom{|D|}{q_{\mathrm{eff}}} \ge 1`$.
5. **Noncomputable `ℝ` vs. computable builders:** Real-valued objectives (`kyFanNorm`, `trimSum`, `eomLoss`, `eomSymMatrix`, `lExt`, `k2LossStar`, `errBreadth`, `graph2CNF`) are marked `noncomputable def`, whereas `60` model, tree, circuit, and witness builders (`31` Tier 1a, `29` strictly choice-free Tier 1b) are computable and audited in `scripts/check_axioms.lean`.

---

## 5. Strict Lean-vs-Prose & Transparency Boundaries

We explicitly preserve every boundary between machine-checked Lean 4.36.0 kernel theorems, external classical consequences, and scope limitations in `paper/Main.tex`:

| Topic | Checked in Lean 4.36.0 Kernel | Scope / Prose Boundary (`Main.tex`) |
| :--- | :--- | :--- |
| **Strongest-attack scope (`Main Thm 2` & `DebateProtocol`)** | `MainTheorem2Spec` proves dominance, two-sided `Sym(S)`, three EOM regimes (Regimes I/II/III; full escalation `γ = 1` is not a separate theorem), $`L_{\mathrm{ext}}`$, Anti-Bang-Bang, and $`k=2`$ 3-subregime Nash for fixed `EOM` on symmetric distance $`d`$ independent-coordinate instances ($`\lvert S \rvert = k`$); `DebateProtocol` models post-transcript adaptive oracle trees `V : (Fin R → Msg × Msg) → OracleTree n` | Fixed `EOM` is not claimed to be Stackelberg-optimal over all judge-aware verifier commitments (preserved as Open Boundary 1); `DebateProtocol` does not include mid-debate verifier-to-prover challenges or oracle-to-prover feedback (note: `Thm 1a, 1b, 3b` impossibility/minimax/LB hold over all arbitrary `R, Msg` judge-unaware protocols, and `Thm 3b` `FT-DQC` fixes raw `concat4Bits`) |
| **Fall-through 35-bit verifier vs. Lean `ftdqcVerifier` (`≤ 19 ≤ 35` bits)** | `ftdqc_circuit_upper_bound` (`FTDQC.lean:988`) proves `ftdqcVerifier` reads at most `2(clog₂ s + 5) + (2k+1)(clog₂ n + 2)` bits (`= 35` for `Maj_7`: $`n=7, s=24, k=1`$) | Because Lean's `ftdqcVerifier` immediately forfeits a prover who raises a false gate-challenge flag, it reads at most `19 ≤ 35` bits on `Maj_7`; `verify/verify_fault_tolerant_oversight.py` (`_run_ftdqc_verifier`) explicitly simulates a fall-through `concat4Bits` `BitQueryTree` witness attaining the exact worst-case `35/35` bound |
| **Thm 4b combinatorial-vs-external complexity boundary** | `MainTheorem4Spec (4b)` proves exact kernel equivalences with `¬ HasVertexCover G (2k)`, `¬ HasVertexCover G (t - 1)`, `G ⊔ K_2` padding, and bipartite König `τ(G) = ν(G)` (`GraphComplexity.lean:569`) | `coNP`-completeness (general graphs, both variable $`k`$ and fixed $`k=1`$) and polynomial-time (`P`) solvability (bipartite graphs) are explicitly separated as external prose corollaries via Karp (1972) and Hopcroft–Karp (1973) |
| **Preliminary exploratory solvers** | **Not used** as proof evidence | Preliminary hypothesis discovery used exact rational LP and symbolic algebra utilities solely as heuristic candidate search prior to exact verification; all shipped proofs use Lean 4.36.0 + Mathlib4 only, and `verify/` uses 100% Python stdlib exact arithmetic (`max_abs_error = 0`) |
| **Compiler lint status** | `0` errors, `0` `sorry`, `0` custom axioms, `0` `native_decide`, `0` `maxHeartbeats` overrides across all 11 modules | `FaultTolerantOversight/MinimaxCore.lean:566` emits 1 harmless Lean unused-variable linter hint (`hγ0`) in addition to Mathlib4 v4.36.0's standard `module`-system import notices |

---

## 6. Axiom, Isolation & Compiler-Override Guard (`scripts/check_axioms.lean`)

- **Tier 0 (`FaultTolerantOversight.Statement` `.olean` isolation):** Loads `FaultTolerantOversight.Statement` independently via `Lean.importModules` (`trustLevel := 0, loadExts := false`), confirming:
  - `12` direct header imports (`10` explicit `Mathlib.*` `public import` lines `L3–L12` plus Lean 4's `2` implicit `Init` imports), **every one** starting with `Init`, `Std`, or `Mathlib`;
  - `3,226` transitive external/toolchain modules and **0** other `FaultTolerantOversight.*` modules;
  - **`0` non-internal user theorems**, `27` Lean 4 compiler-auxiliary internal theorems (filtered by `isCompilerAuxName`), `0` custom axioms, `196` non-internal declarations, `286` total declarations.
- **Tier 1a (`31` computable `def`s, standard `{propext, Classical.choice, Quot.sound}`):** Asserts `!Lean.isNoncomputable && !info.isUnsafe` across `xorSet`, `disagreeSet`, `hammingDist`, `sensitiveBlocks`, `minimalSensitiveBlocks`, `instancePromise`, `OracleArity`, `OracleTree.{leaf,query,chance,queryDepth,distinctQueryBound,maxDistinctQueries,accProb}`, `debateAccProb`, `powersetLe`, `liftedFBSLPObj`, `BitQueryTree.{eval,oracleQueriesOn}`, `pureMixedP1`, `pureMixedP0`, `vec3`, `histU1`, `histU0`, `ftdqcMajorityLoop`, `ftdqcVerifier`, `maj7Promise`, `graphC5`, `graphK12`, `graphK33`, and `c5BlockFamily`.
- **Tier 1b (`29` choice-free computable `def`s, strictly `{propext, Quot.sound}` — zero `Classical.choice`):** Asserts `!Lean.isNoncomputable && !info.isUnsafe` with zero `Classical.choice` across `runTranscriptAux`, `runTranscript`, `hubCNF`, `evalCircuitFuel`, `evalCircuitTrace`, `evalCircuit`, `BitQueryArity`, `BitQueryTree.{leaf,readBit,queryOracle,transcriptQueries,oracleQueries}`, `concat4Bits`, `pureP1Strat`, `pureP0Strat`, `hubRef`, `hubCoord`, `spokeL`, `spokeR`, `hubBlock`, `u1Count`, `bayesErrNat`, `decodeBits`, `readNatBits`, `encodeFTDQCResp1`, `encodeFTDQCResp0`, `ftdqcCheckGate`, `ordPair`, and `maj7Circuit` (`18` with empty axiom list `[]`, `7` with `[propext]`, `4` with `[propext, Quot.sound]`). Together Tiers 1a + 1b audit `60` computable definitions.
- **Tier 2 (`78` principal theorems across all 10 proof modules):** Strictly inside `{propext, Classical.choice, Quot.sound}` and `!info.isUnsafe`, covering all `7` headline specification theorems in `FaultTolerantOversight/Master.lean` plus `71` principal theorems across `KyFanLP` through `NonVacuity`.
- **Tier 3 (`12`-file compiler-override & `unsafe` source guard):** Strips comments, strings, raw strings, and char literals across all `11` declaration modules + thin barrel `FaultTolerantOversight.lean`, rejecting `unsafe`, `implemented_by`, `csimp`, and attribute `implemented_by`/`extern`/`csimp`.

---

## 7. 11-Module Acyclic Dependency DAG & Synchronized Checksums

All 11 declaration modules are strictly acyclic and stay below `2,000` lines each (`FaultTolerantOversight.lean` is a `24`-line / `1,066`-byte zero-declaration root barrel excluded from `leanchecker`; `Challenge.lean` is `245` lines / `19,281` bytes / `ac4a13693d31a8cc`, and `Solution.lean` is `10` lines / `304` bytes / `1f5446ab72017060`).

| # | Module (`FaultTolerantOversight/`) | Direct Local Imports | Lines | Bytes | `src_thm` | `kernel_thm` | `sha256[:16]` |
| :---: | :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| 0 | `Statement.lean` | *(none — 10 `Mathlib.*` only)* | `649` | `44,821` | `0` | `0` | `d62f30c192761d27` |
| 1 | `KyFanLP.lean` | `Statement` | `1,425` | `84,091` | `25` | `26` | `c6abeb91e068136a` |
| 2 | `MinimaxCore.lean` | `Statement`, `KyFanLP` | `905` | `52,073` | `20` | `20` | `d57f72dc3c1bda4c` |
| 3 | `HubSeparation.lean` | `Statement`, `KyFanLP`, `MinimaxCore` | `1,067` | `58,108` | `27` | `27` | `bd0e82a4f7d321fd` |
| 4 | `SycophancyPhase.lean` | `Statement`, `MinimaxCore` | `1,999` | `118,931` | `42` | `42` | `704242bc5453c52d` |
| 5 | `SycophancyK2.lean` | `Statement`, `SycophancyPhase` | `529` | `29,788` | `9` | `9` | `21ae60980f38e702` |
| 6 | `CondorcetBreadth.lean` | `Statement`, `MinimaxCore` | `1,992` | `116,146` | `42` | `42` | `7474f3a0c008d274` |
| 7 | `FTDQC.lean` | `Statement`, `MinimaxCore` | `1,209` | `67,819` | `37` | `48` | `730136a9056339c3` |
| 8 | `GraphComplexity.lean` | `Statement`, `MinimaxCore` | `611` | `32,005` | `17` | `17` | `82d588abc0ca080b` |
| 9 | `NonVacuity.lean` | `Statement`..`GraphComplexity` (9 mods) | `457` | `24,511` | `13` | `13` | `e7a7c6dc959fa69f` |
| 10 | `Master.lean` | all 10 modules above | `130` | `7,030` | `7` | `7` | `3a6a8d100f08060f` |
| — | **Total (11 declaration modules)** | — | **`10,973`** | **`635,323`** | **`239`** | **`251`** | — |
| — | `FaultTolerantOversight.lean` (thin barrel) | all 11 modules | `24` | `1,066` | `0` | `0` | `467f9927245f7d6f` |
| — | **Total (12 library `.lean` files)** | — | **`10,997`** | **`636,389`** | **`239`** | **`251`** | — |

*(Across all 11 declaration modules, total kernel declarations are `1,571` = `522` non-internal + `935` internal compiler-auxiliary theorems + `114` internal non-theorem auxiliaries.)*
