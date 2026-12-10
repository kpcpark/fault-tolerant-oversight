# Human Specification Review Guide (`REVIEW_GUIDE.md`)

This guide maps every mathematical definition, parameter, side condition, and headline theorem
of the accompanying standalone original manuscript (`paper/Main.tex`) — conservatively extending
three canonical anchors:

> - **A1:** Jonah Brown-Cohen, Geoffrey Irving, and Georgios Piliouras, *Scalable AI Safety via Doubly-Efficient Debate*, ICML 2024 ([`arXiv:2311.14125v1`](https://arxiv.org/abs/2311.14125), Section 8 open problem on bounded-subset oracle errors and Section 4.2 human-judgment modeling).
> - **A2:** Jonah Brown-Cohen, Geoffrey Irving, Simon C. Marshall, Ilan Newman, Georgios Piliouras, and Mario Szegedy, *Debate is efficient with your time*, Feb 2026 ([`arXiv:2602.08630v1`](https://arxiv.org/abs/2602.08630), Definition 1, Theorems 6, 9, 13–14, and Section 6 human-value oracle budget).
> - **A3:** Jiawei Li, Zhiyang Xun, Lijie Chen, and Jonah Brown-Cohen, *How to Have a Sensitive Debate: An Instance-Optimal Protocol for AI Debate*, Oct 2026 ([`arXiv:2610.02557v1`](https://arxiv.org/abs/2610.02557), Definitions 3.3–3.4, Theorems 4.2, 5.1, 5.3, and Section 6 relaxing the perfect-oracle assumption).

one-to-one onto the **single proof-free Lean 4.36.0 specification file**
[`FaultTolerantOversight/Statement.lean`](FaultTolerantOversight/Statement.lean) (`645` lines, `44,717` bytes, `sha256: b9d9d44be3ab6685...`, `10` explicit `Mathlib.*` imports on lines `1–10`, `0` local imports, `0` user theorems/proofs).

A human referee does **not** need to read the `10,284` lines of downstream proofs across the other 10 modules to trust logical validity: once the definitions and `: Prop` statements in `FaultTolerantOversight/Statement.lean` are accepted as faithful to the FT-OVERSIGHT model and anchors A1/A2/A3, the Lean 4.36.0 kernel, `scripts/check_axioms.lean`, `scripts/specification_checks.lean`, and sequential `lake env leanchecker -v` replay establish every theorem from the standard axioms `{propext, Classical.choice, Quot.sound}` alone.

---

## 1. Quick-Reference Audit Commands

```bash
# 1. Fetch prebuilt Mathlib4 v4.36.0 cache (no Mathlib source compilation)
lake exe cache get

# 2. Build all 11 acyclic declaration modules and thin root barrel FaultTolerantOversight.lean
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
| $`x \oplus S,\; d_H(u, v)`$ | `BitVecN`, `xorSet`, `disagreeSet`, `hammingDist` (`L30–L33`) | Bitstring $`x \in \{0,1\}^n`$, coordinate flip on $`S \subseteq [n]`$, disagreement set, Hamming distance |
| $`(\mathcal{D}_0, \mathcal{D}_1),\; \mathcal{S}_z(f)`$ | `PromisePair`, `.Valid`, `.HasExactSep`, `sensitiveBlocks`, `instancePromise` (`L35–L47`) | Disjoint nonempty promise pair with min distance $`d`$; sensitive blocks at $`z`$ (`A3 Thm. 5.3` when $`\mathcal{D}_1=\{z\}`$) |
| $`T,\; \mathrm{acc}(T; \gamma, x, S)`$ | `OracleTree`, `.Valid`, `.Deterministic`, `.queryDepth`, `.maxDistinctQueries`, `.accProb` (`L50–L104`) | Adaptive randomized $`(k, \gamma)`$ blind-spot verifier tree (`WType`); escalation rate $`\gamma \in [0,1]`$ |
| $`\Pi = (V, P_1, P_0)`$ | `DebateProtocol`, `.Valid`, `.ValidDet`, `debateAccProb`, `DebateAchievesGap` (`L106–L157`) | Judge-unaware $`R`$-round 2-prover debate with post-transcript adaptive oracle tree $`V`$ |
| $`\|r\|_{(k)},\; \mathrm{Trim}_k(r, B)`$ | `powersetLe`, `kyFanNorm`, `trimSum`, `fbsPrimalObj`, `fbsDualObj` (`L161–L180`) | Ky-Fan $`k`$-norm, $`k`$-trimmed block sum, primal/dual 1-query PVG `fbs_k` minimax objectives |
| $`f_m(x)`$ | `LiftedFBSLPFeasible`, `liftedFBSLPObj`, `hubCNF` (`L181–L191`) | $`O(Mn)`$ lifted LP and monotone 3-CNF Hub $`\bigwedge_{j=1}^m (x_0 \lor x_{2j-1} \lor x_{2j})`$ ($`n=2m+1`$) |
| $`L_{\mathrm{EOM}},\; M^{(q)}_{j,t},\; L_{\mathrm{ext}},\; L^*_{k=2}`$ | `eomConfigLoss`, `eomLoss`, `eomCellLoss`, `eomSymMatrix`, `lExt`, `k2LossStar` (`L195–L229`) | Judge-aware `EOM` loss ($`q_{\mathrm{eff}} = \min(q, \lvert D \rvert)`$, symmetric tie `1/2`), $`(k+1)\times(k+1)`$ matrix, $`q=1`$ floor, $`k=2`$ 3-regime value |
| $`\mathrm{err}_{\mathrm{breadth}}(d, k, q)`$ | `errBreadth` (`L233–L237`) | Hypergeometric majority error on $`q`$ distinct draws from $`d`$ bits with $`k`$ blind spots (tie $`1/2`$) |
| $`C(n, s),\; \mathrm{FT\text{-}DQC}`$ | `FanIn2Circuit`, `.Acyclic`, `evalCircuit`, `CircuitRobust`, `BitQueryTree`, `concat4Bits`, `FTDQCProtocol` (`L239–L316`) | Acyclic fan-in-2 circuit, $`(2k+1)`$-robustness, deterministic bit-query tree, fixed raw concatenation `(m1 \|\| m0 \|\| r1 \|\| r0)` |
| $`f_G,\; \tau(G),\; \nu(G)`$ | `GraphHasEdge`, `graph2CNF`, `IsVertexCover`, `HasVertexCover`, `padDisjointEdgeAdj`, `IsMatching`, `IsBipartite` (`L318–L329`) | Monotone 2-CNF graph claim ($`E \ne \emptyset`$), vertex cover, $`G \sqcup K_2`$ padding, matching, bipartiteness |

---

## 3. Three-Column Boundary Sheet (Anchors A1/A2/A3 & Manuscript ↔ Lean 4 ↔ Exact Side Conditions)

| Mathematical Concept / Anchor Ref | Lean Identifier (`Module:Line`) | Exact Inequality / Side Condition / Boundary |
| :--- | :--- | :--- |
| Base claim, blocks & blind-spot oracle (`A1 Def. 4.1`, `A2 §2`, `A3 Def. 3.3, Thm. 5.3`) | `PromisePair`, `OracleTree`, `DebateProtocol`, `PVGAchievesGap`, `DebateAchievesGap` (`Statement.lean:35–157`) | $`\mathcal{D}_0, \mathcal{D}_1`$ nonempty disjoint; $`\lvert S \rvert \le k`$; escalation $`\gamma \in [0,1]`$ revealed to verifier; judge-unaware honest provers depend only on $`x`$ |
| **Foundation (`FoundationSpec`)** (`A3 Def. 3.3–3.4` $`k=0`$, König 1931) | `FoundationSpec` (`Statement.lean:335–351`; `Master.lean:53`; `KyFanLP.lean:924`; `GraphComplexity.lean:438`) | **(i)** $`n>0, \mathcal{B}\ne\emptyset, \gamma\in[0,1]`$: $`\mathrm{fbsPrimalObj}(k=0) = \max_p \min_B p(B) = \min_\mu \max_i \sum_{B\ni i}\mu_B = 1/\mathrm{fbs}_z(f)`$; **(ii)** bipartite $`G \implies \tau(G)=\nu(G)`$ |
| **Main Thm 1(a)** (Coupling impossibility, dichotomy & uniform floor) | `MainTheorem1Spec` (`Statement.lean:360–375`; `MinimaxCore.lean:175,203,805,858`) | $`d \le 2k, \gamma = 0 \implies \Delta \le 0`$ for arbitrary $`R, \mathrm{Msg}, q`$; $`\Delta_1^{\mathrm{PVG,*}} > 0 \iff \Delta_1^{\mathrm{Deb,*}} > 0 \iff d_z \ge 2k+1`$; uniform floor $`\frac{d_z - 2k}{n}`$ |
| **Main Thm 1(b)** (1-query Debate minimax & PVG `fbs_k` Farkas duality) | `MainTheorem1Spec` (`Statement.lean:377–398`; `MinimaxCore.lean:775`; `KyFanLP.lean:561,1394`) | Debate ($`d \ge 1, \gamma \in [0,1]`$, symmetric `c_abs = 1/2`): $`\Delta_1^{\mathrm{Deb,*}} = \max(\gamma, 1 - (1-\gamma)\frac{2k}{d})`$; PVG ($`n>0, \mathcal{B}\ne\emptyset$`): exact primal-dual equality `fbsPrimalObj = fbsDualObj` |
| **Main Thm 1(c)** (Hub $`f_m`$ separation, `VoSA`, `VoD` & adaptive PVG LB) | `MainTheorem1Spec` (`Statement.lean:400–422`; `HubSeparation.lean:923,985`) | $`\forall m \ge 1, \gamma \in [0,1]`$: $`k=0 \implies 1`$; $`k=1`$: `vOpt` $= \max(\frac{1+2\gamma}{2m+1}, \gamma)$, `vNaive` $= \max(\frac{1+2\gamma}{2m+1}, 2\gamma-1)$, `vDeb` $= \frac{1+2\gamma}{3}$; at $`\gamma=1/2`$, `VoSA` $= 1$ ($`m=1`$) and $`\frac{2m+1}{4}`$ ($`m \ge 2`$); at $`\gamma=0`$, `VoD` $= \frac{2m+1}{3}$; adaptive $`q`$-query PVG $`\Delta \le \min(1, q/m)`$ |
| **Main Thm 2(a)** (Dominance, two-sided `Sym(S)` & 4-region phase diagram) | `MainTheorem2Spec` (`Statement.lean:429–455`; `SycophancyPhase.lean:471,1277,1378,1663,1698`) | $`\lvert S \rvert = k, d \ge 2k+1, d+k \le n, q \ge 1, \gamma \in [0,1]`$, $`q_{\mathrm{eff}} = \min(q, \lvert D \rvert)`$: outside $`S`$ flip deletion, oversized-block shrink to $`d`$, two-sided `Sym(S)` averaging to `eomSymMatrix`; Region I ($`1\le q \le 2k, \gamma=0$`): $`j=k`$ gives $`0`$; Region II ($`1\le q \le 2k, \gamma\in(0,1)`$): universal Braess $`\exists \varepsilon > 0`$; Region III ($`q \ge 2k+1, \gamma\in(0,1)`$): $`j=0`$ unique 0-loss, $`j \ge 1 \implies \ge \frac{q_{\mathrm{eff}}}{d+j}\gamma(1-\gamma)^{q_{\mathrm{eff}}-1} > 0`$ |
| **Main Thm 2(b)** ($`q=1`$ floor $`L_{\mathrm{ext}}`$, block/`k=1` saddle & $`\gamma_W > 1/2`$) | `MainTheorem2Spec` (`Statement.lean:457–477`; `SycophancyPhase.lean:1785,1880,1905`) | $`L_{\mathrm{ext}}(d,k,\gamma) = \frac{\gamma(1-\gamma)k}{\gamma d + (1-\gamma)(d+k)} > 0`$ strictly dominates all $`1 \le j < k`$ vs extremal mixture; $`\gamma_W = \frac{\sqrt{d+k}}{\sqrt{d+k}+\sqrt{d}} \in (1/2, 1)`$ maximizes $`L_{\mathrm{ext}}`$; exact $`2\times 2`$ saddle at $`k=1`$ and on block-module instances |
| **Main Thm 2(c)** ($`k \ge 2`$ Anti-Bang-Bang & exact $`k=2`$ 3-subregime Nash) | `MainTheorem2Spec` (`Statement.lean:479–493`; `SycophancyK2.lean:50,155,280,381,484`) | $`\forall k \ge 2, 1 \le t < k`$: $`\{0,k\}`$ loss $`= L_{\mathrm{ext}}(1 + \frac{2t(k-t)}{k(d+k-2t)}) > L_{\mathrm{ext}}`$; for $`k=2, \forall d \ge 5, \gamma \in (0,1)`$: exact rational `k2LossStar d γ` $`> L_{\mathrm{ext}}`$, Subregime A ($`\gamma \le 1/d`$) mandatory $`p'_0 = 0`$, Subregime B ($`1/d < \gamma < d/(d+1)`$) full support $`p_0,p_1,p_2 > 0`$, Subregime C ($`\gamma \ge d/(d+1)`$) $`p_1 = 0`$ (mandatory $`p'_1 = 0`$ for $`\gamma > d/(d+1)`$) |
| **Main Thm 3(a)** (Allocation law, Hypergeometric Condorcet & breadth optimality) | `MainTheorem3Spec` (`Statement.lean:500–533`; `CondorcetBreadth.lean:29,255,343,446,1128,1645,1853,1907,1939`) | 0-error $`\iff 2\|a\|_{(k)} \le q-1`$ ($`q=2k+1 \iff \forall i, a_i \le 1`$); Parity Plateau ($`r \ge 1, 2r \le d, k \le d`$); Condorcet Step ($`2r+1 \le d`$) with factor $`(d-2k)`$; binomial unimodality; universal upper/lower $`1 - 2(1-\gamma)^q \mathrm{err}_{\mathrm{breadth}}(d,k,q)`$; strict distinct-coordinate dominance for odd $`3 \le q \le 2k+1, \gamma < 1`$; plateau break at $`\gamma \in (0,1)`$ |
| **Main Thm 3(b)** (2-round fixed-`concat4Bits` `FT-DQC` & $`q \ge 2k+1`$ LB) | `MainTheorem3Spec` (`Statement.lean:535–551`; `FTDQC.lean:263,984,1184`) | Acyclic $`(2k+1)`$-robust $`C(n,s)`$: fixed `concat4Bits` 2-round deterministic 0-error verifier using $`\le 2k+1`$ oracle queries (`0` on gate cheat) and $`\le 2(\mathrm{clog}_2 s + 5) + (2k+1)(\mathrm{clog}_2 n + 2)`$ transcript bits; matching adaptive deterministic LB $`q \ge 2k+1`$ for all nonempty $`(\mathcal{D}_0, \mathcal{D}_1)`$ |
| **Main Thm 4(a)** (Variational Ky-Fan/Trimmed-Sum & $`O(Mn)`$ lifted LP) | `MainTheorem4Spec` (`Statement.lean:559–579`; `KyFanLP.lean:43,56,128,145,886`) | $`\forall r \ge 0`$: exact attainment of $`\|r\|_{(k)} = \min(k\tau + \sum s_i)`$ and $`\mathrm{Trim}_k(r, B) = \max(\sum_{i\in B}\eta_i - k\sigma)`$; exact `liftedFBSLPObj = fbsPrimalObj` optimum equivalence |
| **Main Thm 4(b)** (Monotone 2-CNF graph combinatorial dichotomy) | `MainTheorem4Spec` (`Statement.lean:581–608`; `GraphComplexity.lean:53,118,200,264,565`) | `GraphHasEdge G` ($`\tau \ge 1`$): `sensitiveBlocks = IsVertexCover`, $`k=0`$ trivial (`1` / `1/2`), variable $`k \ge 1`$ $`\Delta > 0 \iff \neg\mathrm{HasVertexCover}(G, 2k)`$, padding $`G \sqcup K_2`$, fixed $`k=1`$ ($`t \ge 3`$) $`\Delta \ge 1 - 2/t \iff \neg\mathrm{HasVertexCover}(G, t-1)`$, bipartite König $`\tau = \nu`$ collapse |
| **Non-Vacuity (`NV1`–`NV5`)** | `NonVacuitySpec` (`Statement.lean:613–638`; `NonVacuity.lean:448`; `Master.lean:118`) | Hub $`m=1, 3`$ (`sep=3`), $`k=2, d=5`$ 3-subregimes (`43/1580, 9/98, 9/250`) & `q=5` snap-back, `errBreadth 5 1 (1,2,3)` & 24-gate 3-robust `Maj_7` (`35` bits), $`C_5, K_{1,2}, K_{3,3}`$, and $`C_5`$ 5-block `fbs = 2/5` |

---

## 4. Specification Sanity Checks (`SpecSanity`) & Implicit Conventions

Every check below is machine-checked in `FaultTolerantOversight/Master.lean` (`nonVacuitySpec`) or in [`scripts/specification_checks.lean`](scripts/specification_checks.lean) (run in CI).

### 4.1 Positive Examples & Negative Trap Counterexamples
- **Invalid promise pairs, trees, circuits, and graphs rejected (`scripts/specification_checks.lean` §1):** Empty $`\mathcal{D}_0`$ (`invalid_empty_D0`), overlapping $`\mathcal{D}_0 \cap \mathcal{D}_1 \ne \emptyset`$ (`invalid_non_disjoint_promise`), negative leaf probability `-1` (`invalid_negative_leaf_prob`), leaf probability `2 > 1` (`invalid_gt_one_leaf_prob`), non-deterministic leaf `1/2` (`invalid_nondet_half_leaf`), chance node under `Deterministic` (`invalid_det_chance_node`), self-looping cyclic gate (`invalid_cyclic_gate`), and edgeless graph `⊥` (`invalid_edgeless_graph`) are all formally refuted.
- **Positive structural & worked-example checks (`scripts/specification_checks.lean` §2–§3):** `hubCNF 1` separates `1^3` from `0^3`, `concat4Bits` preserves raw 4-block bit ordering, `errBreadth 5 1 (1, 2, 3) = (1/5, 1/5, 0)`, Hub $`f_3`$ achieves $`\gamma^*_3 = 1/5`$, `VoSA = 7/4` at $`\gamma = 1/2`$, `VoD = 7/3` at $`\gamma = 0`$, and `k2LossStar 5` strictly exceeds `lExt 5 2` across all three subregimes (`43/1580 > 9/340`, `9/98 > 1/12`, `9/250 > 9/260`).

### 4.2 Dual-Definition & Derived Equivalences
- Exact `k = 0` collapse: `fbsPrimalObj B_fam hB 0 γ p p = inf_B ∑_{i∈B} p_i = sup_i ∑_{B∋i} μ_B = 1 / fbs_z(f)` (`KyFanLP.lean:924`, recovering `A3 Def. 3.3–3.4`).
- Exact `O(Mn)` lifted LP equivalence: `liftedFBSLPObj` optimum equals `fbsPrimalObj` optimum for all $`n > 0, \mathcal{B} \ne \emptyset, k \ge 0, \gamma \in [0,1]`$ (`KyFanLP.lean:886`).
- Exact two-sided `Sym(S)` reduction: both Prover-1 and Prover-0 uniform orbit averages of `eomLoss S A1 B q γ` equal `eomSymMatrix d k q γ j t` (`SycophancyPhase.lean:1277`).
- Exact 2-CNF vertex-cover characterization: `B ∈ sensitiveBlocks (graph2CNF G) 0^n ↔ IsVertexCover G B` and `HasVertexCover G m ↔ HasVertexCover (G ⊔ K_2) (m + 1)` (`GraphComplexity.lean:53,118`).

### 4.3 Canonical-Anchor Baseline Reproductions (`FoundationSpec`)
- **A3 fractional block sensitivity duality (`k = 0`):** Exact primal-dual equality `inf_B p(B) = sup_i ∑_{B∋i} μ_B` matching `A3 Def. 3.3–3.4` (`KyFanLP.lean:924`).
- **König's theorem (1931) on bipartite graphs:** `IsBipartite G → HasMinVertexCoverSize G τ → HasMaxMatchingSize G ν → τ = ν`, proved from Mathlib's finite Hall marriage theorem (`GraphComplexity.lean:438`).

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
3. **Raw transcript layout (`concat4Bits`):** `FTDQCProtocol` fixes the 4-block raw bitstring concatenation `(m1 || m0 || r1 || r0)` in `Statement.lean:297–316` with zero preprocessing or encoding fields inside the `∃`-quantified structure.
4. **Effective sample size `q_eff`:** `eomLoss` and `eomCellLoss` clamp sample size to `qEff := min q |D|` so $`|D| \ge 1`$ always ensures $`\binom{|D|}{q_{\mathrm{eff}}} \ge 1`$.
5. **Noncomputable `ℝ` vs. computable builders:** Real-valued objectives (`kyFanNorm`, `trimSum`, `eomLoss`, `eomSymMatrix`, `lExt`, `k2LossStar`, `errBreadth`, `graph2CNF`) are marked `noncomputable def`, whereas `60` model, tree, circuit, and witness builders (`31` Tier 1a, `29` strictly choice-free Tier 1b) are computable and audited in `scripts/check_axioms.lean`.

---

## 5. Strict Lean-vs-Prose & Transparency Boundaries

We explicitly preserve every boundary between machine-checked Lean 4.36.0 kernel theorems, external classical consequences, and scope limitations in `paper/Main.tex`:

| Topic | Checked in Lean 4.36.0 Kernel | Scope / Prose Boundary (`Main.tex`) |
| :--- | :--- | :--- |
| **Strongest-attack scope (`Main Thm 2` & `DebateProtocol`)** | `MainTheorem2Spec` proves dominance, two-sided `Sym(S)`, 4-region phase diagram, $`L_{\mathrm{ext}}`$, Anti-Bang-Bang, and $`k=2`$ 3-subregime Nash for fixed `EOM` on symmetric distance $`d`$ independent-coordinate instances ($`\lvert S \rvert = k`$); `DebateProtocol` models post-transcript adaptive oracle trees `V : (Fin R → Msg × Msg) → OracleTree n` | Fixed `EOM` is not claimed to be Stackelberg-optimal over all judge-aware verifier commitments (preserved as Open Boundary 1); `DebateProtocol` does not include mid-debate verifier-to-prover challenges or oracle-to-prover feedback (note: `Thm 1a, 1b, 3b` impossibility/minimax/LB hold over all arbitrary `R, Msg` judge-unaware protocols, and `Thm 3b` `FT-DQC` fixes raw `concat4Bits`) |
| **Fall-through 35-bit verifier vs. Lean `ftdqcVerifier` (`≤ 19 ≤ 35` bits)** | `ftdqc_circuit_upper_bound` (`FTDQC.lean:984`) proves `ftdqcVerifier` reads at most `2(clog₂ s + 5) + (2k+1)(clog₂ n + 2)` bits (`= 35` for `Maj_7`: $`n=7, s=24, k=1`$) | Because Lean's `ftdqcVerifier` immediately forfeits a prover who raises a false gate-challenge flag, it reads at most `19 ≤ 35` bits on `Maj_7`; `verify/verify_fault_tolerant_oversight.py` (`_run_ftdqc_verifier`) explicitly simulates a fall-through `concat4Bits` `BitQueryTree` witness attaining the exact worst-case `35/35` bound |
| **Thm 4b combinatorial-vs-external complexity boundary** | `MainTheorem4Spec (4b)` proves exact kernel equivalences with `¬ HasVertexCover G (2k)`, `¬ HasVertexCover G (t - 1)`, `G ⊔ K_2` padding, and bipartite König `τ(G) = ν(G)` (`GraphComplexity.lean:565`) | `coNP`-completeness (general graphs, both variable $`k`$ and fixed $`k=1`$) and polynomial-time (`P`) solvability (bipartite graphs) are explicitly separated as external prose corollaries via Karp (1972) and Hopcroft–Karp (1973) |
| **Preliminary exploratory solvers** | **Not used** as proof evidence | Preliminary hypothesis discovery used exact rational LP and symbolic algebra utilities solely as heuristic candidate search prior to exact verification; all shipped proofs use Lean 4.36.0 + Mathlib4 only, and `verify/` uses 100% Python stdlib exact arithmetic (`max_abs_error = 0`) |
| **Compiler lint status** | `0` errors, `0` `sorry`, `0` custom axioms, `0` `native_decide`, `0` `maxHeartbeats` overrides across all 11 modules | `FaultTolerantOversight/MinimaxCore.lean:562` emits 1 harmless Lean unused-variable linter hint (`hγ0`) in addition to Mathlib4 v4.36.0's standard `module`-system import notices |

---

## 6. Axiom, Isolation & Compiler-Override Guard (`scripts/check_axioms.lean`)

- **Tier 0 (`FaultTolerantOversight.Statement` `.olean` isolation):** Loads `FaultTolerantOversight.Statement` independently via `Lean.importModules` (`trustLevel := 0, loadExts := false`), confirming:
  - `12` direct header imports (`10` explicit `Mathlib.*` lines `L1–L10` plus Lean 4's `2` implicit `Init` imports), **every one** starting with `Init`, `Std`, or `Mathlib`;
  - `3,226` transitive external/toolchain modules and **0** other `FaultTolerantOversight.*` modules;
  - **`0` non-internal user theorems**, `27` Lean 4 compiler-auxiliary internal theorems (filtered by `isCompilerAuxName`), `0` custom axioms, `196` non-internal declarations, `286` total declarations.
- **Tier 1a (`31` computable `def`s, standard `{propext, Classical.choice, Quot.sound}`):** Asserts `!Lean.isNoncomputable && !info.isUnsafe` across `xorSet`, `disagreeSet`, `hammingDist`, `sensitiveBlocks`, `minimalSensitiveBlocks`, `instancePromise`, `OracleArity`, `OracleTree.{leaf,query,chance,queryDepth,distinctQueryBound,maxDistinctQueries,accProb}`, `debateAccProb`, `powersetLe`, `liftedFBSLPObj`, `BitQueryTree.{eval,oracleQueriesOn}`, `pureMixedP1`, `pureMixedP0`, `vec3`, `histU1`, `histU0`, `ftdqcMajorityLoop`, `ftdqcVerifier`, `maj7Promise`, `graphC5`, `graphK12`, `graphK33`, and `c5BlockFamily`.
- **Tier 1b (`29` choice-free computable `def`s, strictly `{propext, Quot.sound}` — zero `Classical.choice`):** Asserts `!Lean.isNoncomputable && !info.isUnsafe` with zero `Classical.choice` across `runTranscriptAux`, `runTranscript`, `hubCNF`, `evalCircuitFuel`, `evalCircuitTrace`, `evalCircuit`, `BitQueryArity`, `BitQueryTree.{leaf,readBit,queryOracle,transcriptQueries,oracleQueries}`, `concat4Bits`, `pureP1Strat`, `pureP0Strat`, `hubRef`, `hubCoord`, `spokeL`, `spokeR`, `hubBlock`, `u1Count`, `bayesErrNat`, `decodeBits`, `readNatBits`, `encodeFTDQCResp1`, `encodeFTDQCResp0`, `ftdqcCheckGate`, `ordPair`, and `maj7Circuit` (`18` with empty axiom list `[]`, `7` with `[propext]`, `4` with `[propext, Quot.sound]`). Together Tiers 1a + 1b audit `60` computable definitions.
- **Tier 2 (`78` principal theorems across all 10 proof modules):** Strictly inside `{propext, Classical.choice, Quot.sound}` and `!info.isUnsafe`, covering all `7` headline specification theorems in `FaultTolerantOversight/Master.lean` plus `71` principal theorems across `KyFanLP` through `NonVacuity`.
- **Tier 3 (`12`-file compiler-override & `unsafe` source guard):** Strips comments, strings, raw strings, and char literals across all `11` declaration modules + thin barrel `FaultTolerantOversight.lean`, rejecting `unsafe`, `implemented_by`, `csimp`, and attribute `implemented_by`/`extern`/`csimp`.

---

## 7. 11-Module Acyclic Dependency DAG & Synchronized Checksums

All 11 declaration modules are strictly acyclic and stay below `2,000` lines each (`FaultTolerantOversight.lean` is a `22`-line / `981`-byte zero-declaration root barrel excluded from `leanchecker`).

| # | Module (`FaultTolerantOversight/`) | Direct Local Imports | Lines | Bytes | `src_thm` | `kernel_thm` | `sha256[:16]` |
| :---: | :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| 0 | `Statement.lean` | *(none — 10 `Mathlib.*` only)* | `645` | `44,717` | `0` | `0` | `b9d9d44be3ab6685` |
| 1 | `KyFanLP.lean` | `Statement` | `1,421` | `84,029` | `25` | `26` | `5307c75526fea523` |
| 2 | `MinimaxCore.lean` | `Statement`, `KyFanLP` | `901` | `52,011` | `20` | `20` | `e7b6da1bd83358f2` |
| 3 | `HubSeparation.lean` | `Statement`, `KyFanLP`, `MinimaxCore` | `1,063` | `58,053` | `27` | `27` | `e70717c1806d0bf8` |
| 4 | `SycophancyPhase.lean` | `Statement`, `MinimaxCore` | `1,995` | `118,876` | `42` | `42` | `7f064c141b2df448` |
| 5 | `SycophancyK2.lean` | `Statement`, `SycophancyPhase` | `525` | `29,740` | `9` | `9` | `6d1e7876261200c9` |
| 6 | `CondorcetBreadth.lean` | `Statement`, `MinimaxCore` | `1,988` | `116,091` | `42` | `42` | `ad6fa849e86208b2` |
| 7 | `FTDQC.lean` | `Statement`, `MinimaxCore` | `1,205` | `67,771` | `37` | `48` | `a97cdbf6bb536fa1` |
| 8 | `GraphComplexity.lean` | `Statement`, `MinimaxCore` | `607` | `31,950` | `17` | `17` | `d05c4737098bd110` |
| 9 | `NonVacuity.lean` | `Statement`..`GraphComplexity` (9 mods) | `453` | `24,433` | `13` | `13` | `9267c87bb953a8c5` |
| 10 | `Master.lean` | all 10 modules above | `126` | `6,926` | `7` | `7` | `a7012f2a4fb1a462` |
| — | **Total (11 declaration modules)** | — | **`10,929`** | **`634,597`** | **`239`** | **`251`** | — |
| — | `FaultTolerantOversight.lean` (thin barrel) | all 11 modules | `22` | `981` | `0` | `0` | `a8070a7fbc4d8ceb` |
| — | **Total (12 exported `.lean` files)** | — | **`10,951`** | **`635,578`** | **`239`** | **`251`** | — |

*(Across all 11 declaration modules, total kernel declarations are `1,571` = `522` non-internal + `935` internal compiler-auxiliary theorems + `114` internal non-theorem auxiliaries.)*
