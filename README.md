# Fault-Tolerant Scalable Oversight: Exact Minimax Thresholds, Sycophancy Phase Transitions, and Complexity Boundaries in Prover-Verifier and Debate Games

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](lean-toolchain)
[![Mathlib4 v4.36.0](https://img.shields.io/badge/Mathlib4-v4.36.0-informational)](lake-manifest.json)
[![Kernel: 0 sorry | standard axioms](https://img.shields.io/badge/Kernel-0%20sorry%20%7C%20standard%20axioms-brightgreen)](scripts/check_axioms.lean)
[![Human Audit: Statement.lean (645 lines)](https://img.shields.io/badge/Human%20Audit-Statement.lean%20(645%20lines)-blueviolet)](FaultTolerantOversight/Statement.lean)
[![Verify CI](https://github.com/kpcpark/fault-tolerant-oversight/actions/workflows/verify.yml/badge.svg)](https://github.com/kpcpark/fault-tolerant-oversight/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25069274.svg)](https://doi.org/10.5281/zenodo.25069274)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Formally verified in **Lean 4.36.0 + Mathlib4** (`10,929` lines across `11` strictly acyclic declaration modules plus `22`-line zero-declaration thin root barrel `FaultTolerantOversight.lean` = `10,951` total lines in independent namespace `FaultTolerantOversight`; `239` source theorems / `251` non-internal kernel theorems / `1,571` total kernel declarations; `0` `sorry` placeholders, `0` custom axioms, `0` `native_decide`, `0` `maxHeartbeats` overrides; fail-closed `scripts/check_axioms.lean` with Tier 0 `.olean` isolation on `FaultTolerantOversight.Statement`, Tier 1a/1b computability audit on `60` definitions [`29` strictly choice-free inside `[propext, Quot.sound]`, `31` under standard three axioms], Tier 2 audit on `78` principal theorems across all `10` proof modules strictly inside `[propext, Classical.choice, Quot.sound]`, Tier 3 compiler-override & `unsafe` source guard across all `12` exported `.lean` files, machine-checked `scripts/specification_checks.lean`, and required sequential `lake env leanchecker -v` `.olean` replay) paired with a **proof-free human-auditable specification [`FaultTolerantOversight/Statement.lean`](FaultTolerantOversight/Statement.lean) (`645` lines, Mathlib-only imports; mapped 1:1 to canonical anchors and the manuscript in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md))**, a **pure Python 3.10+ standard-library** exact verification suite (`verify/verify_fault_tolerant_oversight.py` & `verify/test_verify.py`, `max_abs_error = 0`), a self-contained full-proof standalone original manuscript (`paper/Main.tex`), and structured project metadata (`formalization.yaml`).

> **Fault-Tolerant Scalable Oversight: Exact Minimax Thresholds, Sycophancy Phase Transitions, and Complexity Boundaries in Prover-Verifier and Debate Games**
> Yoon-Jong Lee (2026) — Standalone original study conservatively extending Brown-Cohen–Irving–Piliouras (ICML 2024, [`arXiv:2311.14125v1`](https://arxiv.org/abs/2311.14125)), Brown-Cohen–Irving–Marshall–Newman–Piliouras–Szegedy (Feb 2026, [`arXiv:2602.08630v1`](https://arxiv.org/abs/2602.08630)), and Li–Xun–Chen–Brown-Cohen (Oct 2026, [`arXiv:2610.02557v1`](https://arxiv.org/abs/2610.02557)).

- **Zenodo Archive (Concept DOI, all versions):** [`10.5281/zenodo.25069274`](https://doi.org/10.5281/zenodo.25069274)
- **Zenodo Version DOI (`v1.0.0`):** [`10.5281/zenodo.25069275`](https://doi.org/10.5281/zenodo.25069275)
- **Repository:** [`kpcpark/fault-tolerant-oversight`](https://github.com/kpcpark/fault-tolerant-oversight)
- **Manuscript:** [`paper/Main.pdf`](paper/Main.pdf) ([`paper/Main.tex`](paper/Main.tex))
- **Proof-free specification & audit map:** [`FaultTolerantOversight/Statement.lean`](FaultTolerantOversight/Statement.lean) · [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)
- **Formalization metadata:** [`formalization.yaml`](formalization.yaml)

---

## What a Human Must Check

Machine checking guarantees that every derivation obeys Lean 4's kernel rules, but human inspection is essential to confirm that the formal definitions faithfully model persistent blind spots, gold escalation, judge-unaware vs. judge-aware regimes, and recovery of the canonical anchors. Inspect the single proof-free file **[`FaultTolerantOversight/Statement.lean`](FaultTolerantOversight/Statement.lean)** (`645` lines) together with **[`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)** (notation table, three-column boundary sheet, specification sanity checks, mutation audit table, and implicit conventions):

1. **Zero proof code & Mathlib-only isolation (Tier 0 `.olean` check):** `FaultTolerantOversight/Statement.lean` declares `10` explicit `import Mathlib.*` lines (`L1–L10`; `12` direct header imports including Lean 4's `2` implicit `Init` entries), `0` local imports (`3,226` transitive external/toolchain modules, `0` other `FaultTolerantOversight.*` modules), `0` user `theorem`/`lemma`/`example`/`by` proofs (`27` Lean 4 compiler-auxiliary lemmas filtered by `isCompilerAuxName`), and `196` non-internal / `286` total kernel declarations.
2. **Conservative extension & two explicit information regimes:** Three free parameters $`(q, k, \gamma)`$ extend A1/A2/A3: query budget $`q`$, persistent blind-spot set $`S \subseteq [n]`$ with $`\lvert S \rvert \le k`$ (immune to re-querying), and per-query gold-oracle escalation rate $`\gamma \in [0, 1]`$. Setting $`k = 0`$ recovers exact $`1 / \mathrm{fbs}_z(f)`$ (`FoundationSpec`). **Judge-Unaware** (unknown $`S`$, Main Theorems 1, 3, 4) and **Judge-Aware** (prover-known $`\lvert S \rvert = k`$, fixed Expert-Override Majority `EOM` with $`q_{\mathrm{eff}} = \min(q, \lvert D \rvert)`$ and symmetric tie `1/2`, Main Theorem 2) are explicitly separated.
3. **Fail-closed kernel, computability & source audit (`scripts/check_axioms.lean`):**
   - **Compile-time specification locks:** definitional equality between `faultTolerantOversightMasterSpec` (`FaultTolerantOversight/Master.lean`) + all `6` sub-specification theorems and the `: Prop` specs in `FaultTolerantOversight/Statement.lean`.
   - **Tier 0:** standalone `.olean` isolation of `FaultTolerantOversight.Statement` (`trustLevel := 0, loadExts := false`).
   - **Tier 1a (`31` defs) & Tier 1b (`29` defs):** `60` exported computable definitions checked `!isNoncomputable && !isUnsafe`; `29` (including `runTranscript`, `hubCNF`, `evalCircuit`, `BitQueryTree`, `concat4Bits`, `decodeBits`, `readNatBits`, `encodeFTDQCResp1/0`, `ftdqcCheckGate`, and `maj7Circuit`) are strictly free of `Classical.choice` (`[propext, Quot.sound]`, `18` with `[]`), while `31` model/tree/witness builders use standard `[propext, Classical.choice, Quot.sound]` via Mathlib `ℝ`/`Finset` proof fields.
   - **Tier 2 (`78` theorems):** principal theorems spanning all `10` proof modules inside `[propext, Classical.choice, Quot.sound]` with `!isUnsafe`.
   - **Tier 3 (`12` `.lean` files):** strips comments/strings/raw strings/char literals and rejects `unsafe`, `implemented_by`, `csimp`, and attribute `implemented_by`/`extern`/`csimp` (enforced in both `scripts/check_axioms.lean` and `.github/workflows/verify.yml`), followed by `scripts/specification_checks.lean` and required sequential `lake env leanchecker -v` `.olean` replay.

---

## 1. Summary of Main Results

| Result | Scope & Exact Statement | Lean Spec Theorem |
| :--- | :--- | :--- |
| **Foundation** | Exact $`k = 0`$ recovery of fractional block sensitivity duality $`1 / \mathrm{fbs}_z(f)`$ (`A3 Def. 3.3–3.4`) and bipartite König duality $`\tau(G) = \nu(G)`$ isolated from headline novelty | `foundationSpec` (`Master.lean` / `KyFanLP.lean` / `GraphComplexity.lean`) |
| **Main Theorem 1 (Minimax Thresholds, `fbs_k` Duality & Hub Separation)** | **(1a)** Coupling impossibility $`d \le 2k, \gamma = 0 \implies \Delta \le 0`$ for arbitrary $`R, \mathrm{Msg}, q`$; feasibility dichotomy $`\Delta_1^{\mathrm{PVG,*}} > 0 \iff \Delta_1^{\mathrm{Deb,*}} > 0 \iff d_z \ge 2k+1`$ & uniform floor $`\frac{d_z - 2k}{n}`$; **(1b)** exact 1-query Debate minimax $`\max(\gamma, 1 - (1-\gamma)\frac{2k}{d})`$ (symmetric abstention `c_abs = 1/2`) & exact 1-query PVG `fbs_k` strong Farkas duality; **(1c)** monotone 3-CNF Hub $`f_m`$ ($`n = 2m+1, k = 1`$): $`\Delta_1^{\mathrm{PVG,*}} = \max(\frac{1+2\gamma}{2m+1}, \gamma)`$ vs naive $`\max(\frac{1+2\gamma}{2m+1}, 2\gamma - 1)`$ ($`\gamma^*_m = \frac{1}{2m-1}`$, $`\mathrm{VoSA} = \frac{2m+1}{4}`$ at $`\gamma = 1/2`$ for $`m \ge 2`$, $`\mathrm{VoD} = \frac{2m+1}{3}`$ at $`\gamma = 0`$) and adaptive $`q`$-query PVG lower bound $`\le \min(1, q/m)`$ | `mainTheorem1Spec` (`Master.lean` / `KyFanLP.lean` / `MinimaxCore.lean` / `HubSeparation.lean`) |
| **Main Theorem 2 (Judge-Aware Sycophancy Phase Diagram & $`k = 2`$ Nash)** | **(2a)** Unconditional outside $`S`$ and oversized-block dominance + two-sided `Sym(S)` reduction ($`d+k \le n`$) + fixed `EOM` ($`q_{\mathrm{eff}} = \min(q, \lvert D \rvert)`$) 4-region phase diagram: Region I ($`1 \le q \le 2k, \gamma=0`$) full sycophancy 0-loss, Region II ($`1 \le q \le 2k, \gamma \in (0,1)`$) universal Braess accuracy–honesty paradox, Region III ($`q \ge 2k+1, \gamma \in (0,1)`$) discontinuous truthfulness snap-back to unique pure honesty; **(2b)** universal $`q = 1`$ floor $`L_{\mathrm{ext}}(d, k, \gamma)`$ with $`\gamma_W \in (1/2, 1)`$ & exact $`k = 1`$/block saddle; **(2c)** universal $`k \ge 2`$ Anti-Bang-Bang factor $`1 + \frac{2t(k-t)}{k(d+k-2t)}`$ and exact $`k = 2, \forall d \ge 5, \gamma \in (0, 1)`$ 3-subregime rational Nash ($`\gamma_1 = 1/d, \gamma_2 = d/(d+1)`$, mandatory honesty extinction in A and re-entry in C) | `mainTheorem2Spec` (`Master.lean` / `SycophancyPhase.lean` / `SycophancyK2.lean`) |
| **Main Theorem 3 (Hypergeometric Condorcet, Breadth & `FT-DQC`)** | **(3a)** Allocation 0-error $`\iff 2\|a\|_{(k)} \le q - 1`$; exact Hypergeometric Parity Plateau and Condorcet Step with factor $`(d - 2k)`$; binomial-unimodality likelihood ratio; universal adaptive breadth optimality $`1 - 2(1-\gamma)^q \mathrm{err}_{\mathrm{breadth}}(d, k, q)`$ with strict distinct-support dominance for odd $`3 \le q \le 2k+1, \gamma < 1`$ and escalation plateau breaking; **(3b)** 2-round fixed-`concat4Bits` deterministic 0-error `FT-DQC` for $`(2k+1)`$-robust fan-in-2 circuits ($`\le 2k+1`$ oracle queries, `0` on gate cheat, $`\le 2(\mathrm{clog}_2 s + 5) + (2k+1)(\mathrm{clog}_2 n + 2)`$ transcript bits) & matching adaptive deterministic lower bound $`q \ge 2k+1`$ | `mainTheorem3Spec` (`Master.lean` / `CondorcetBreadth.lean` / `FTDQC.lean`) |
| **Main Theorem 4 ($`O(Mn)`$ Lifted LP & 2-CNF Graph Dichotomy)** | **(4a)** Exact variational Ky-Fan and Trimmed-Sum attainment & $`O(Mn)`$ lifted LP equivalence; **(4b)** `GraphHasEdge`-guarded monotone 2-CNF graph dichotomy: `sensitiveBlocks = IsVertexCover`, $`k = 0`$ triviality, variable $`k \ge 1`$ & fixed $`k = 1`$ ($`t \ge 3`$) exact `¬ HasVertexCover` equivalences, $`G \sqcup K_2`$ padding, and bipartite König $`\tau = \nu`$ collapse (external Karp 1972 `coNP`-completeness vs. Hopcroft–Karp 1973 `P` tractability) | `mainTheorem4Spec` (`Master.lean` / `KyFanLP.lean` / `GraphComplexity.lean`) |
| **Non-Vacuity (`NV1`–`NV5`)** | Concrete kernel witnesses across all four main theorems (Hub $`m = 1, 3`$, $`k = 2, d = 5`$ 3-subregime rationals & $`q = 5`$ snap-back, `errBreadth` & 24-gate 3-robust `Maj_7` 35-bit budget, $`C_5 / K_{1,2} / K_{3,3}`$, and $`C_5`$ 5-block `fbs = 2/5`) | `nonVacuitySpec` (`Master.lean` / `NonVacuity.lean`) |

---

## 2. Lean-vs-Prose & Transparency Boundaries

Full details are tabulated in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) §5:

- **Strongest-attack scope (`Main Thm 2` & `DebateProtocol`):** Main Theorem 2 analyzes the judge-aware regime with the verifier fixed to Expert-Override Majority (`EOM`, $`q_{\mathrm{eff}} = \min(q, \lvert D \rvert)`$, symmetric tie `1/2`) on symmetric distance $`d`$ independent-coordinate instances ($`\lvert S \rvert = k`$) rather than optimizing over arbitrary Stackelberg verifier commitments (preserved as Open Boundary 1). Likewise, `DebateProtocol` models post-transcript adaptive oracle trees `V : (Fin R → Msg × Msg) → OracleTree n` without mid-debate verifier-to-prover challenges or oracle-to-prover feedback (noting that `Main Theorems 1a, 1b, 3b` impossibility, minimax, and lower bounds hold over all arbitrary `R, Msg` judge-unaware protocols, and `3b` `FT-DQC` fixes raw `concat4Bits`).
- **Fall-through 35-bit witness vs. Lean `ftdqcVerifier` (`≤ 19 ≤ 35` bits):** For the 24-gate 3-robust `Maj_7` witness ($`n = 7, s = 24, k = 1`$), the theorem bound is $`2(\lceil\log_2 24\rceil + 5) + 3(\lceil\log_2 7\rceil + 2) = 35`$ transcript bits. Lean's `ftdqcVerifier` (`FTDQC.lean:930`) immediately forfeits a prover who raises a false gate-challenge flag and therefore reads at most `19 ≤ 35` bits, while `verify/verify_fault_tolerant_oversight.py` (`_run_ftdqc_verifier`) explicitly simulates a fall-through `concat4Bits` `BitQueryTree` witness attaining the exact worst-case `35/35` bit bound (`384/384` gate cheats caught with `0` oracle queries; `8,192/8,192` adversarial debates verified).
- **Main Theorem 4(b) combinatorial-vs-external complexity boundary:** Lean 4 formally proves the exact combinatorial equivalences with `¬ HasVertexCover G (2k)`, `¬ HasVertexCover G (t - 1)` ($`t \ge 3`$), disjoint-edge padding $`G \sqcup K_2`$, and bipartite König duality $`\tau(G) = \nu(G)`$; `coNP`-completeness (general graphs) and polynomial-time (`P`) solvability (bipartite graphs) are explicitly separated as external prose corollaries via Karp (1972) and Hopcroft–Karp (1973).
- **Compiler lint note:** `FaultTolerantOversight/MinimaxCore.lean:562` emits 1 harmless Lean unused-variable linter hint (`hγ0`) in addition to Mathlib4 v4.36.0's standard module-system notices (`0` errors, `0` `sorry`, `0` custom axioms).

---

## 3. Standalone Python Verification Suite & Exploratory Solver Disclosure

The standalone verifier in [`verify/verify_fault_tolerant_oversight.py`](verify/verify_fault_tolerant_oversight.py) (`verify/test_verify.py`, `7` pytest tests, `< 1s`) uses **100% Python 3.10+ standard library only** (`fractions.Fraction` and arbitrary-precision integers, `max_abs_error = "0"`; `pytest` is used solely as the optional test runner; see [`verify/requirements.txt`](verify/requirements.txt)).

- **Exploratory solver disclosure:** During preliminary hypothesis discovery (not shipped as proof evidence), exact rational LP and symbolic algebra utilities were used solely as heuristic candidate search prior to exact rational verification. Every check in `verify/verify_fault_tolerant_oversight.py` is 100% pure-stdlib exact arithmetic, and every theorem in the paper is proved in the Lean 4.36.0 kernel.

---

## 4. Open Boundaries Preserved

The following four questions remain **open** and are not claimed:

1. **Closed-form piecewise-rational judge-aware equilibria for arbitrary $`k \ge 3`$ and Stackelberg-optimal judge-aware verifier design beyond fixed `EOM`** (beyond our universal $`L_{\mathrm{ext}}`$ floor, $`k \ge 2`$ Anti-Bang-Bang separation, and complete $`k = 2`$ 3-subregime solution).
2. **Tight recursive depth $`d`$ tree composition of `fbs_k` under persistent blind spots across internal nodes** (beyond single-step / collapsed-tree analysis matching `A3 Thm. 5.3`).
3. **Computationally bounded provers with obfuscated traces under persistent blind spots** (extending polynomial-time provers to fault-tolerant `FT-DQC`).
4. **Continuous, correlated, or adaptive reward-model bias channels beyond binary bit-flip blind spots $`\lvert S \rvert \le k`$**.

---

## 5. Repository Layout

```text
fault-tolerant-oversight/
├── FaultTolerantOversight.lean         # Thin 0-declaration root barrel (22 lines)
├── FaultTolerantOversight/
│   ├── Statement.lean                  # Proof-free Mathlib-only spec (645L, 0 user thms)
│   ├── KyFanLP.lean                    # Ky-Fan/Trimmed-Sum, O(Mn) LP, fbs_k duality & k=0 (1,421L)
│   ├── MinimaxCore.lean                # Hybrid coupling, Thm 1a dichotomy & Thm 1b Debate (901L)
│   ├── HubSeparation.lean              # Thm 1c Hub f_m VoSA/VoD & adaptive PVG q/m LB (1,063L)
│   ├── SycophancyPhase.lean            # Thm 2a/2b dominance, Sym(S), 4-region EOM & k=1 (1,995L)
│   ├── SycophancyK2.lean               # Thm 2c k>=2 Anti-Bang-Bang & k=2 3-subregime Nash (525L)
│   ├── CondorcetBreadth.lean           # Thm 3a Hypergeometric Condorcet & breadth opt. (1,988L)
│   ├── FTDQC.lean                      # Thm 3b fixed-concat4Bits 2-round FT-DQC & q>=2k+1 (1,205L)
│   ├── GraphComplexity.lean            # Thm 4b 2-CNF vertex cover, G+K_2 & bipartite König (607L)
│   ├── NonVacuity.lean                 # Concrete kernel witnesses NV1-NV5 (453L)
│   └── Master.lean                     # All 6 headline specs & master conjunction (126L)
├── scripts/
│   ├── check_axioms.lean               # Fail-closed Tier 0 / 1a / 1b / 2 / 3 audit
│   └── specification_checks.lean       # Machine-checked SpecSanity & edge-case checks
├── verify/
│   ├── verify_fault_tolerant_oversight.py  # Pure-stdlib exact Fraction verifier (max_abs_error = 0)
│   ├── test_verify.py                  # 7 pytest verification checks (< 1s)
│   └── requirements.txt                # Zero external runtime dependencies
├── paper/
│   ├── Main.tex                        # Self-contained full-proof standalone manuscript
│   └── Main.pdf                        # Compiled manuscript (pdflatex 2-pass, 0 warnings)
├── .github/workflows/verify.yml        # Serial build, check_axioms, spec_checks, leanchecker, pytest
├── formalization.yaml                  # Mathlib-initiative v0.4 formalization metadata
├── REVIEW_GUIDE.md                     # Notation, 3-col boundary sheet, SpecSanity, checksums
├── CITATION.cff                        # Machine-readable citation metadata
├── lakefile.toml / lake-manifest.json / lean-toolchain
└── LICENSE                             # MIT License
```

---

## AI-Assistance and Methodology Disclosure

In the spirit of full scientific transparency, proof exploration, exact Python verification coding, Lean 4 formalization, and manuscript drafting were predominantly AI-assisted using Google Antigravity under the author's direction. The human author directed problem selection, model minimalism and canonical-anchor fidelity, soundness constraints, line-by-line auditing of `FaultTolerantOversight/Statement.lean` against the canonical anchors (`arXiv:2311.14125v1`, `arXiv:2602.08630v1`, `arXiv:2610.02557v1`), prior-art attribution, and explicit preservation of Lean-vs-prose and open-problem boundaries. All mathematical claims are independently machine-checked by the Lean 4.36.0 kernel against pinned Mathlib4 `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) without `sorry`, custom axioms, or compiler-override hooks.

---

## License & Contact

Released under the [MIT License](LICENSE).

Open to research collaboration, specification reviews, and formal-verification inquiries: kpclee22@gmail.com | ORCID: https://orcid.org/0009-0003-8085-8815
