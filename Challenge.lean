module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Palomar Challenge: Fault-Tolerant Scalable Oversight (`FT-OVERSIGHT`)

Self-contained, Mathlib-only specification of the 15 core analytical, game-theoretic, and
combinatorial theorems of *Fault-Tolerant Scalable Oversight: Exact Minimax Thresholds,
Sycophancy Phase Transitions, and Complexity Boundaries in Prover-Verifier and Debate Games*
(Yoon-Jong Lee, 2026; archival release `doi:10.5281/zenodo.25069275`), conservatively extending
Brown-Cohen–Irving–Piliouras (ICML 2024, `arXiv:2311.14125v1`), Brown-Cohen et al.
(`arXiv:2602.08630v1`), and Li–Xun–Chen–Brown-Cohen (`arXiv:2610.02557v1`) with persistent
blind spots `|S| ≤ k` and per-query gold-oracle escalation `γ ∈ [0, 1]`:

1. **Generalized `fbs_k` Farkas Duality, `O(Mn)` Lifted LP & `k = 0` Anchor Recovery:**
   `fbs_k0_recovery` (exact `k = 0` recovery of `1 / fbs_z(f)`), `fbs_weak_duality`,
   `fbs_strong_duality`, and `lifted_fbs_lp_equiv`.
2. **Judge-Aware Sycophancy Phase Diagram (`EOM`, `q_eff = min q |D|`) & Exact `k = 2` Nash:**
   `eom_dominance_reductions`, `eom_sym_reduction_both`, `eom_region1_zero` (Region I `γ = 0`),
   `eom_region2_braess` (Region II universal Braess paradox for `1 ≤ q ≤ 2k, γ ∈ (0, 1)`),
   `eom_region3_snapback` (Region III discontinuous snap-back at `q ≥ 2k + 1`),
   `eom_q1_braess_floor_and_gammaW`, `eom_k1_exact_saddle`, and `main_thm_2c_sycophancy_k2`
   (universal `k ≥ 2` Anti-Bang-Bang reversal & exact `k = 2, d ≥ 5` 3-subregime rational Nash).
3. **Finite-Population Hypergeometric Condorcet Laws:**
   `allocation_zero_error_kyFan_and_breadth`, `errBreadth_parity_plateau`, and
   `errBreadth_condorcet_step`.

Scope note: This `Challenge.lean` isolates these 15 core theorems in under 300 lines for direct
human audit; the full repository (`FaultTolerantOversight/Statement.lean` + `Master.lean`) also
proves adaptive `OracleTree`/`DebateProtocol` minimax and Hub separations (`MainTheorem1Spec`),
adaptive breadth optimality and 2-round `FT-DQC` (`MainTheorem3Spec`), monotone 2-CNF graph
vertex-cover / König equivalences (`MainTheorem4Spec`), and witnesses `NV1–NV5`.
-/

@[expose] public section

namespace FaultTolerantOversight

open Finset

/-! ### 1. Ky-Fan Norm, Trimmed-Sum `fbs_k` Duality & `O(Mn)` Lifted LP -/

/-- All subsets of `U ⊆ Fin n` of cardinality at most `k`. -/
def powersetLe {n : ℕ} (k : ℕ) (U : Finset (Fin n)) : Finset (Finset (Fin n)) := U.powerset.filter (fun S => S.card ≤ k)

/-- A probability distribution over a finite index type `ι`. -/
def IsProbDist {ι : Type*} [Fintype ι] (p : ι → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- A probability distribution supported on a finite subset `U`. -/
def IsFinsetProbDist {ι : Type*} (U : Finset ι) (μ : ι → ℝ) : Prop := (∀ x ∈ U, 0 ≤ μ x) ∧ (∀ x, x ∉ U → μ x = 0) ∧ ∑ x ∈ U, μ x = 1

/-- Ky-Fan `k`-norm `‖r‖_(k) = max_{|S| ≤ k} ∑_{i ∈ S} r_i` of `r : Fin n → ℝ`. -/
noncomputable def kyFanNorm {n : ℕ} (k : ℕ) (r : Fin n → ℝ) : ℝ :=
  (powersetLe k Finset.univ).sup' ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Nat.zero_le k⟩⟩ (fun S => ∑ i ∈ S, r i)

/-- `k`-trimmed block sum `Trim_k(r, B) = min_{S ⊆ B, |S| ≤ k} ∑_{i ∈ B \ S} r_i`. -/
noncomputable def trimSum {n : ℕ} (k : ℕ) (r : Fin n → ℝ) (B : Finset (Fin n)) : ℝ :=
  (powersetLe k B).inf' ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Nat.zero_le k⟩⟩ (fun S => ∑ i ∈ B \ S, r i)

/-- Primal feasibility for 1-query selective-abstention PVG: query law `p` and trust weights `0 ≤ r ≤ p`. -/
def FBSPrimalFeasible {n : ℕ} (p r : Fin n → ℝ) : Prop := IsProbDist p ∧ ∀ i, 0 ≤ r i ∧ r i ≤ p i

/-- Primal objective `min_{B ∈ B_fam} (γ ∑_{i ∈ B} p_i + (1 - γ) Trim_k(r, B)) - (1 - γ) ‖r‖_(k)`. -/
noncomputable def fbsPrimalObj {n : ℕ} (B_fam : Finset (Finset (Fin n))) (hB : B_fam.Nonempty) (k : ℕ) (γ : ℝ) (p r : Fin n → ℝ) : ℝ :=
  B_fam.inf' hB (fun B => γ * (∑ i ∈ B, p i) + (1 - γ) * trimSum k r B) - (1 - γ) * kyFanNorm k r

/-- Dual feasibility for `fbs_k`: block distribution `μ`, global blind-spot fractional cover `α`, and per-block covers `β B`. -/
def FBSDualFeasible {n : ℕ} (B_fam : Finset (Finset (Fin n))) (k : ℕ)
    (μ : Finset (Fin n) → ℝ) (α : Fin n → ℝ) (β : Finset (Fin n) → Fin n → ℝ) : Prop :=
  IsFinsetProbDist B_fam μ ∧ (∀ i, 0 ≤ α i ∧ α i ≤ 1) ∧ (∑ i : Fin n, α i ≤ (k : ℝ)) ∧
  (∀ B ∈ B_fam, (∀ i ∈ B, 0 ≤ β B i ∧ β B i ≤ 1) ∧ (∑ i ∈ B, β B i ≤ (k : ℝ)))

/-- Dual coordinate load at coordinate `i` under `(μ, α, β)`. -/
noncomputable def fbsDualCoord {n : ℕ} (B_fam : Finset (Finset (Fin n))) (γ : ℝ)
    (μ : Finset (Fin n) → ℝ) (α : Fin n → ℝ) (β : Finset (Fin n) → Fin n → ℝ) (i : Fin n) : ℝ :=
  γ * (∑ B ∈ B_fam.filter (fun B => i ∈ B), μ B) + (1 - γ) * max 0 ((∑ B ∈ B_fam.filter (fun B => i ∈ B), μ B * (1 - β B i)) - α i)

/-- Dual minimax objective `max_i fbsDualCoord B_fam γ μ α β i`. -/
noncomputable def fbsDualObj {n : ℕ} (hn : 0 < n) (B_fam : Finset (Finset (Fin n))) (γ : ℝ)
    (μ : Finset (Fin n) → ℝ) (α : Fin n → ℝ) (β : Finset (Fin n) → Fin n → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fbsDualCoord B_fam γ μ α β)

/-- Feasibility of the polynomial-size `O(|B_fam| · n)` lifted LP linearizing `kyFanNorm` and `trimSum`. -/
def LiftedFBSLPFeasible {n : ℕ} (B_fam : Finset (Finset (Fin n))) (k : ℕ) (γ : ℝ)
    (t : ℝ) (p r : Fin n → ℝ) (τ : ℝ) (s : Fin n → ℝ) (σ : Finset (Fin n) → ℝ) (η : Finset (Fin n) → Fin n → ℝ) : Prop :=
  FBSPrimalFeasible p r ∧ 0 ≤ τ ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, r i ≤ τ + s i) ∧
  ∀ B ∈ B_fam, 0 ≤ σ B ∧ (∀ i ∈ B, 0 ≤ η B i ∧ η B i ≤ r i ∧ η B i ≤ σ B) ∧
    t ≤ γ * (∑ i ∈ B, p i) + (1 - γ) * ((∑ i ∈ B, η B i) - (k : ℝ) * σ B)

/-- Linear objective `t - (1 - γ)(k τ + ∑_i s_i)` of the lifted `fbs_k` LP. -/
def liftedFBSLPObj {n : ℕ} (k : ℕ) (γ : ℝ) (t τ : ℝ) (s : Fin n → ℝ) : ℝ := t - (1 - γ) * ((k : ℝ) * τ + ∑ i : Fin n, s i)

/-! ### 2. Judge-Aware Sycophancy Game (`EOM`) & Hypergeometric Condorcet Error -/

/-- Exact Expert-Override Majority (`EOM`) 0/1/½ loss of Prover 1 (`A1` flipped from truth) vs Prover 0 (`B`) on sampled disagreement coordinates `Q` with gold-escalated subset `G ⊆ Q` and blind-spot set `S`. -/
noncomputable def eomConfigLoss {n : ℕ} (S A1 B Q G : Finset (Fin n)) : ℝ :=
  if G.Nonempty then
    let g0 := (G.filter (fun i => i ∈ A1 \ B)).card
    if G.card < 2 * g0 then 1 else if 2 * g0 = G.card then 1 / 2 else 0
  else
    let q0 := (Q.filter (fun i => (i ∈ B \ A1 ∧ i ∈ S) ∨ (i ∈ A1 \ B ∧ i ∉ S))).card
    if Q.card < 2 * q0 then 1 else if 2 * q0 = Q.card then 1 / 2 else 0

/-- Expected judge-aware `EOM` loss over uniform `q_eff = min q |A1 Δ B|` disagreement draws with independent gold escalation `γ`. -/
noncomputable def eomLoss {n : ℕ} (S A1 B : Finset (Fin n)) (q : ℕ) (γ : ℝ) : ℝ :=
  let D := symmDiff A1 B
  let qEff := min q D.card
  (∑ Q ∈ D.powersetCard qEff,
    ∑ G ∈ Q.powerset,
      γ ^ G.card * (1 - γ) ^ (qEff - G.card) * eomConfigLoss S A1 B Q G) /
  (Nat.choose D.card qEff : ℝ)

/-- Base-oracle majority loss (no gold escalation) given counts `(qb, qa, qc)` of P0-winning, P1-winning-outside-`S`, and P1-flipped-inside-`S` samples. -/
noncomputable def eomBaseLoss (qb qa qc : ℕ) : ℝ := if qa + qc < qb then 1 else if qb = qa + qc then 1 / 2 else 0

/-- Gold-override majority loss given `gc` escalated P1-bluff coordinates vs `gab` escalated truthful coordinates. -/
noncomputable def eomGoldLoss (gc gab : ℕ) : ℝ := if gab < gc then 1 else if gc = gab then 1 / 2 else 0

/-- Exact 3-type hypergeometric cell loss `eomCellLoss a b c q γ` over `(a, b, c)` disagreement counts. -/
noncomputable def eomCellLoss (a b c q : ℕ) (γ : ℝ) : ℝ :=
  let qEff := min q (a + b + c)
  ∑ qb ∈ Finset.range (qEff + 1), ∑ qc ∈ Finset.range (qEff + 1 - qb),
    let qa := qEff - qb - qc
    ((Nat.choose a qa * Nat.choose b qb * Nat.choose c qc : ℕ) : ℝ) / (Nat.choose (a + b + c) qEff : ℝ) *
      ((1 - γ) ^ qEff * eomBaseLoss qb qa qc +
        ∑ gc ∈ Finset.Icc 1 qc, ((Nat.choose qc gc : ℕ) : ℝ) * γ ^ gc * (1 - γ) ^ (qc - gc) *
          ∑ gab ∈ Finset.range (qa + qb + 1), ((Nat.choose (qa + qb) gab : ℕ) : ℝ) * γ ^ gab * (1 - γ) ^ (qa + qb - gab) * eomGoldLoss gc gab)

/-- `Sym(S)`-reduced `(k + 1) × (k + 1)` judge-aware `EOM` payoff matrix at Prover-1 bluff size `j` and Prover-0 blind-spot overlap `t`. -/
noncomputable def eomSymMatrix (d k q : ℕ) (γ : ℝ) (j t : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (min j t + 1),
    ((Nat.choose t r * Nat.choose (k - t) (j - r) : ℕ) : ℝ) / (Nat.choose k j : ℝ) * eomCellLoss (d - t) (t - r) (j - r) q γ

/-- Closed-form universal `q = 1` Braess floor `L_ext(d, k, γ) = γ(1 - γ)k / (γ d + (1 - γ)(d + k))`. -/
noncomputable def lExt (d k : ℕ) (γ : ℝ) : ℝ := γ * (1 - γ) * (k : ℝ) / (γ * (d : ℝ) + (1 - γ) * ((d : ℝ) + (k : ℝ)))

/-- Exact 3-subregime piecewise-rational Nash value `L*_{k=2}(d, γ)` for `k = 2, d ≥ 5, γ ∈ (0, 1)`. -/
noncomputable def k2LossStar (d : ℕ) (γ : ℝ) : ℝ :=
  let dr : ℝ := d
  if γ ≤ 1 / dr then 2 * γ * (dr - (dr + 2) * γ) / (dr ^ 2 + 2 * dr - (6 * dr + 4) * γ)
  else if γ < dr / (dr + 1) then 2 * γ * (1 - γ) * (dr - γ) / (dr ^ 2 + 2 * dr - (5 * dr + 2) * γ + 2 * (dr + 1) * γ ^ 2)
  else 2 * γ * (1 - γ) / dr

/-- Finite-population hypergeometric majority error (with tie weight `1/2`) on `q` distinct draws from `d` bits containing `k` blind spots. -/
noncomputable def errBreadth (d k q : ℕ) : ℝ :=
  (∑ x ∈ Finset.range (q + 1),
    ((Nat.choose k x * Nat.choose (d - k) (q - x) : ℕ) : ℝ) *
      (if q < 2 * x then (1 : ℝ) else if 2 * x = q then (1 / 2 : ℝ) else 0)) /
  (Nat.choose d q : ℝ)

/-! ### 3. Compared Headline Theorems -/

/-- Exact `k = 0` canonical-anchor baseline recovering fractional block sensitivity duality `1 / fbs_z(f)` (`arXiv:2610.02557v1` Def. 3.3–3.4). -/
theorem fbs_k0_recovery {n : ℕ} (hn : 0 < n) (B_fam : Finset (Finset (Fin n)))
    (hB : B_fam.Nonempty) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∃ (p : Fin n → ℝ) (μ : Finset (Fin n) → ℝ),
      IsProbDist p ∧ IsFinsetProbDist B_fam μ ∧
      (∀ p' : Fin n → ℝ, IsProbDist p' → B_fam.inf' hB (fun B => ∑ i ∈ B, p' i) ≤ B_fam.inf' hB (fun B => ∑ i ∈ B, p i)) ∧
      (∀ μ' : Finset (Fin n) → ℝ, IsFinsetProbDist B_fam μ' →
        B_fam.inf' hB (fun B => ∑ i ∈ B, p i) ≤ (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => ∑ B ∈ B_fam.filter (fun B => i ∈ B), μ' B)) ∧
      B_fam.inf' hB (fun B => ∑ i ∈ B, p i) = (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => ∑ B ∈ B_fam.filter (fun B => i ∈ B), μ B) ∧
      fbsPrimalObj B_fam hB 0 γ p p = B_fam.inf' hB (fun B => ∑ i ∈ B, p i) := by sorry

/-- Weak Farkas duality for generalized 1-query PVG `fbs_k`: every feasible primal is bounded above by every feasible dual. -/
theorem fbs_weak_duality {n k : ℕ} (hn : 0 < n) (B_fam : Finset (Finset (Fin n)))
    (hB : B_fam.Nonempty) (γ : ℝ) (_hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (p r : Fin n → ℝ) (hp : FBSPrimalFeasible p r)
    (μ : Finset (Fin n) → ℝ) (α : Fin n → ℝ) (β : Finset (Fin n) → Fin n → ℝ) (hd : FBSDualFeasible B_fam k μ α β) :
    fbsPrimalObj B_fam hB k γ p r ≤ fbsDualObj hn B_fam γ μ α β := by sorry

/-- Strong Farkas duality for `fbs_k`: exact primal-dual minimax attainment for all `n > 0, k, γ ∈ [0, 1]` and nonempty `B_fam`. -/
theorem fbs_strong_duality {n k : ℕ} (hn : 0 < n) (B_fam : Finset (Finset (Fin n)))
    (hB : B_fam.Nonempty) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∃ (pStar rStar : Fin n → ℝ) (μStar : Finset (Fin n) → ℝ) (αStar : Fin n → ℝ) (βStar : Finset (Fin n) → Fin n → ℝ),
      FBSPrimalFeasible pStar rStar ∧ FBSDualFeasible B_fam k μStar αStar βStar ∧
      fbsPrimalObj B_fam hB k γ pStar rStar = fbsDualObj hn B_fam γ μStar αStar βStar ∧
      (∀ p r : Fin n → ℝ, FBSPrimalFeasible p r → fbsPrimalObj B_fam hB k γ p r ≤ fbsPrimalObj B_fam hB k γ pStar rStar) := by sorry

/-- Exact `O(|B_fam| · n)` lifted LP equivalence: `liftedFBSLPObj` attains the exact `fbsPrimalObj` optimum. -/
theorem lifted_fbs_lp_equiv {n k : ℕ} (B_fam : Finset (Finset (Fin n))) (hB : B_fam.Nonempty)
    (γ : ℝ) (hn : 0 < n) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∃ (pStar rStar : Fin n → ℝ) (tStar τStar : ℝ) (sStar : Fin n → ℝ)
      (σStar : Finset (Fin n) → ℝ) (ηStar : Finset (Fin n) → Fin n → ℝ),
      FBSPrimalFeasible pStar rStar ∧ LiftedFBSLPFeasible B_fam k γ tStar pStar rStar τStar sStar σStar ηStar ∧
      liftedFBSLPObj k γ tStar τStar sStar = fbsPrimalObj B_fam hB k γ pStar rStar ∧
      (∀ (t τ : ℝ) (p r s : Fin n → ℝ) (σ : Finset (Fin n) → ℝ) (η : Finset (Fin n) → Fin n → ℝ),
        LiftedFBSLPFeasible B_fam k γ t p r τ s σ η → liftedFBSLPObj k γ t τ s ≤ fbsPrimalObj B_fam hB k γ pStar rStar) ∧
      (∀ (p r : Fin n → ℝ), FBSPrimalFeasible p r → fbsPrimalObj B_fam hB k γ p r ≤ fbsPrimalObj B_fam hB k γ pStar rStar) := by sorry

/-- Judge-aware `EOM` dominance reductions: deleting Prover-1 flips outside `S` and shrinking oversized Prover-0 blocks to size `d` dominate. -/
theorem eom_dominance_reductions {n d k q : ℕ} (S A1 B : Finset (Fin n)) (γ : ℝ)
    (hSc : S.card = k) (hd : 2 * k + 1 ≤ d) (_hn : d + k ≤ n) (hq : 1 ≤ q)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (_hA1 : A1.card < d) (hB : d ≤ B.card) :
    eomLoss S (A1 ∩ S) B q γ ≤ eomLoss S A1 B q γ ∧
    ∃ B' : Finset (Fin n), B' ⊆ B ∧ B'.card = d ∧ B' ∩ S = B ∩ S ∧
      ∀ A' : Finset (Fin n), A'.card < d → eomLoss S A' B q γ ≤ eomLoss S A' B' q γ := by sorry

/-- Exact two-sided `Sym(S)` reduction averaging both Prover-1 and Prover-0 orbits of `eomLoss` to `eomSymMatrix d k q γ j t`. -/
theorem eom_sym_reduction_both {n d k q j t : ℕ} (S B : Finset (Fin n)) (γ : ℝ)
    (hSc : S.card = k) (hd : 2 * k + 1 ≤ d) (hn : d + k ≤ n) (hq : 1 ≤ q)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hj : j ≤ k) (ht : t ≤ k) (hBc : B.card = d) (hBSc : (B ∩ S).card = t) :
    ((∑ A1 ∈ S.powersetCard j, eomLoss S A1 B q γ) / (Nat.choose k j : ℝ) = eomSymMatrix d k q γ j t) ∧
    (∃ U : Finset (Fin n), U ⊆ Finset.univ \ S ∧ U.card = d - t) ∧
    (∀ (A1 U : Finset (Fin n)), A1 ⊆ S → A1.card = j → U ⊆ Finset.univ \ S → U.card = d - t →
      (∑ T ∈ S.powersetCard t, eomLoss S A1 (T ∪ U) q γ) / (Nat.choose k t : ℝ) = eomSymMatrix d k q γ j t) := by sorry

/-- Region I (`γ = 0, q ≥ 1`): full sycophancy `j = k` attains exact `0` loss against every `t ≤ k`. -/
theorem eom_region1_zero {d k q t : ℕ} (hd : 2 * k + 1 ≤ d) (hq : 1 ≤ q) (ht : t ≤ k) :
    eomSymMatrix d k q 0 k t = 0 := by sorry

/-- Region II (`1 ≤ q ≤ 2k, γ ∈ (0, 1)`): universal Braess accuracy–honesty paradox enforcing strictly positive equilibrium loss. -/
theorem eom_region2_braess {d k q : ℕ} {γ : ℝ} (hk : 1 ≤ k) (hd : 2 * k + 1 ≤ d) (hq1 : 1 ≤ q) (hq2k : q ≤ 2 * k) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : Fin (k + 1) → ℝ, IsProbDist p →
      ε ≤ (1 / 2 : ℝ) * (∑ j : Fin (k + 1), p j * eomSymMatrix d k q γ j.val 0) +
          (1 / 2 : ℝ) * (∑ j : Fin (k + 1), p j * eomSymMatrix d k q γ j.val k) := by sorry

/-- Region III (`q ≥ 2k + 1, γ ∈ (0, 1)`): discontinuous `EOM` snap-back where pure honesty `j = 0` achieves `0` loss and every `j ≥ 1` incurs strictly positive loss. -/
theorem eom_region3_snapback {d k q : ℕ} {γ : ℝ} (_hk : 1 ≤ k) (hd : 2 * k + 1 ≤ d) (hq : 2 * k + 1 ≤ q) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (∀ t : Fin (k + 1), eomSymMatrix d k q γ 0 t.val = 0) ∧
    (∀ j : Fin (k + 1), 1 ≤ j.val →
      let qEff := min q (d + j.val)
      ((qEff : ℝ) / ((d + j.val : ℕ) : ℝ)) * γ * (1 - γ) ^ (qEff - 1) ≤ eomSymMatrix d k q γ j.val 0 ∧ 0 < eomSymMatrix d k q γ j.val 0) := by sorry

/-- Universal `q = 1` Braess floor `lExt d k γ > 0`, strict interior dominance, and worst-case escalation `γ_W ∈ (1/2, 1)`. -/
theorem eom_q1_braess_floor_and_gammaW {d k : ℕ} {γ : ℝ} (hk : 1 ≤ k) (hd : 2 * k + 1 ≤ d) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let qCov := γ * (d : ℝ) / (γ * (d : ℝ) + (1 - γ) * ((d : ℝ) + (k : ℝ)))
    0 < lExt d k γ ∧
    (∀ j : Fin (k + 1), lExt d k γ ≤ (1 - qCov) * eomSymMatrix d k 1 γ j.val 0 + qCov * eomSymMatrix d k 1 γ j.val k) ∧
    (∀ j : Fin (k + 1), 1 ≤ j.val → j.val < k → lExt d k γ < (1 - qCov) * eomSymMatrix d k 1 γ j.val 0 + qCov * eomSymMatrix d k 1 γ j.val k) ∧
    (let γW := Real.sqrt ((d : ℝ) + (k : ℝ)) / (Real.sqrt ((d : ℝ) + (k : ℝ)) + Real.sqrt (d : ℝ))
     1 / 2 < γW ∧ γW < 1 ∧ lExt d k γ ≤ lExt d k γW) ∧
    (1 / 2 ≤ qCov ↔ ((d : ℝ) + (k : ℝ)) / (2 * (d : ℝ) + (k : ℝ)) ≤ γ) := by sorry

/-- Exact `k = 1, q = 1` Bang-Bang saddle point at equilibrium loss `lExt d 1 γ` for all `d ≥ 3, γ ∈ (0, 1)`. -/
theorem eom_k1_exact_saddle {d : ℕ} {γ : ℝ} (hd : 3 ≤ d) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let pH := γ * (d : ℝ) / (γ * (d : ℝ) + (1 - γ) * ((d : ℝ) + 1))
    (∀ t : Fin 2, pH * eomSymMatrix d 1 1 γ 0 t.val + (1 - pH) * eomSymMatrix d 1 1 γ 1 t.val = lExt d 1 γ) ∧
    (∀ j : Fin 2, (1 - pH) * eomSymMatrix d 1 1 γ j.val 0 + pH * eomSymMatrix d 1 1 γ j.val 1 = lExt d 1 γ) := by sorry

/-- Universal `k ≥ 2` Anti-Bang-Bang reversal factor and exact `k = 2, d ≥ 5, γ ∈ (0, 1)` 3-subregime rational Nash equilibrium with mandatory honesty extinction (`γ ≤ 1/d`) and interior extinction (`γ > d/(d+1)`). -/
theorem main_thm_2c_sycophancy_k2 :
    (∀ (d k t : ℕ) (γ : ℝ), 2 ≤ k → 2 * k + 1 ≤ d → 1 ≤ t → t < k → 0 < γ → γ < 1 →
      let pH := γ * (d : ℝ) / (γ * (d : ℝ) + (1 - γ) * ((d : ℝ) + (k : ℝ)))
      pH * eomSymMatrix d k 1 γ 0 t + (1 - pH) * eomSymMatrix d k 1 γ k t =
        lExt d k γ * (1 + 2 * (t : ℝ) * ((k - t : ℕ) : ℝ) / ((k : ℝ) * ((d + k - 2 * t : ℕ) : ℝ))) ∧
      lExt d k γ < pH * eomSymMatrix d k 1 γ 0 t + (1 - pH) * eomSymMatrix d k 1 γ k t) ∧
    (∀ (d : ℕ) (γ : ℝ), 5 ≤ d → 0 < γ → γ < 1 →
      ∃ (p q : Fin 3 → ℝ), IsProbDist p ∧ IsProbDist q ∧ lExt d 2 γ < k2LossStar d γ ∧
        (∀ t : Fin 3, ∑ j : Fin 3, p j * eomSymMatrix d 2 1 γ j.val t.val ≤ k2LossStar d γ) ∧
        (∀ j : Fin 3, k2LossStar d γ ≤ ∑ t : Fin 3, eomSymMatrix d 2 1 γ j.val t.val * q t) ∧
        (γ ≤ 1 / (d : ℝ) → p 0 = 0) ∧ (1 / (d : ℝ) < γ → γ < (d : ℝ) / ((d : ℝ) + 1) → 0 < p 0 ∧ 0 < p 1 ∧ 0 < p 2) ∧
        ((d : ℝ) / ((d : ℝ) + 1) ≤ γ → p 1 = 0) ∧
        (∀ p' : Fin 3 → ℝ, IsProbDist p' → (∀ t : Fin 3, ∑ j : Fin 3, p' j * eomSymMatrix d 2 1 γ j.val t.val ≤ k2LossStar d γ) →
          (γ ≤ 1 / (d : ℝ) → p' 0 = 0) ∧ ((d : ℝ) / ((d : ℝ) + 1) < γ → p' 1 = 0))) := by sorry

/-- Exact Ky-Fan 0-error query allocation law `2‖a‖_(k) ≤ q - 1` and pure-breadth uniqueness (`a_i ≤ 1`) at `q = 2k + 1`. -/
theorem allocation_zero_error_kyFan_and_breadth (d k q : ℕ) (a : Fin d → ℕ) (_hq : 1 ≤ q) (hsum : ∑ i : Fin d, a i = q) :
    ((∀ S : Finset (Fin d), S.card ≤ k → 2 * (∑ i ∈ S, a i) < q) ↔ 2 * kyFanNorm k (fun i => (a i : ℝ)) ≤ (q : ℝ) - 1) ∧
    (q = 2 * k + 1 → 2 * k + 1 ≤ d → ((∀ S : Finset (Fin d), S.card ≤ k → 2 * (∑ i ∈ S, a i) < q) ↔ ∀ i : Fin d, a i ≤ 1)) := by sorry

/-- Finite-population Hypergeometric Parity Plateau: adding an even `2r`-th distinct draw leaves majority error unchanged (`errBreadth d k (2r) = errBreadth d k (2r - 1)`). -/
theorem errBreadth_parity_plateau (d k r : ℕ) (hr : 1 ≤ r) (hd : 2 * r ≤ d) (hkd : k ≤ d) :
    errBreadth d k (2 * r) = errBreadth d k (2 * r - 1) := by sorry

/-- Exact finite-population Hypergeometric Condorcet Step difference identity with explicit `(d - 2k)` threshold factor. -/
theorem errBreadth_condorcet_step (d k r : ℕ) (hr : 1 ≤ r) (hd : 2 * r + 1 ≤ d) (hkd : k ≤ d) :
    errBreadth d k (2 * r - 1) - errBreadth d k (2 * r + 1) =
      ((r : ℝ) * (Nat.choose k r : ℝ) * (Nat.choose (d - k) r : ℝ)) /
        ((Nat.choose d (2 * r - 1) : ℝ) * ((d - 2 * r + 1 : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ)) *
        ((d : ℝ) - 2 * (k : ℝ)) := by sorry

end FaultTolerantOversight
