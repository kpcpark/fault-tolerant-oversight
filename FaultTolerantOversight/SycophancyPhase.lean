module

public import FaultTolerantOversight.Statement
public import FaultTolerantOversight.MinimaxCore
public import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic

/-!
# Fault-Tolerant Scalable Oversight (`FT-OVERSIGHT`)
## Module 4: Judge-Aware Dominance, `Sym(S)` Reduction, 4-Region Phase Diagram & `k = 1` Saddle (`FaultTolerantOversight/SycophancyPhase.lean`)

Establishes `MainTheorem2Spec (2a)` and `(2b)`:
1. Monotone coupling dominance: outside-`S` flip dominance (`W = ∅`) and oversized-block
   dominance (`|B| = d`), via 1-element Pure-Win / Pure-Loss monotonicity under `q_eff = min q |D|`.
2. Exact 3-type cell evaluation `eomLoss = eomCellLoss` and `Sym(S)` symmetry averaging to
   the `(k + 1) × (k + 1)` matrix `eomSymMatrix d k q γ j t`.
3. 4-region phase diagram: Region I (`γ = 0, q ≤ 2k`, Full Sycophancy `0`-loss), Region II
   (`0 < γ < 1, 1 ≤ q ≤ 2k`, Universal Braess Paradox), Region III (`0 < γ < 1, q ≥ 2k + 1`,
   discontinuous EOM snap-back to unique Pure Trace Honesty).
4. Universal `q = 1` Braess floor `lExt`, strict interior exceedance, worst-case escalation
   `γ_worst ∈ (1/2, 1)`, majority honesty threshold, and exact `k = 1` Bang-Bang saddle point.
-/

@[expose] public section

namespace FaultTolerantOversight

open Finset

/-! ### 1. Abstract 4-Type EOM Monotone Coupling & Unconditional Dominance (`MainTheorem2Spec (2a-1)`) -/

/-- Majority-vote tie-broken threshold loss `1` if `m < 2c`, `1/2` if `2c = m`, else `0`. -/
noncomputable def majLoss (m c : ℕ) : ℝ :=
  if m < 2 * c then 1 else if 2 * c = m then 1 / 2 else 0

lemma majLoss_nonneg (m c : ℕ) : 0 ≤ majLoss m c := by
  unfold majLoss; split_ifs <;> norm_num

lemma majLoss_le_one (m c : ℕ) : majLoss m c ≤ 1 := by
  unfold majLoss; split_ifs <;> norm_num

lemma majLoss_mono_c {m c1 c2 : ℕ} (h : c1 ≤ c2) : majLoss m c1 ≤ majLoss m c2 := by
  unfold majLoss; split_ifs <;> first | omega | norm_num

lemma majLoss_anti_m {m1 m2 c : ℕ} (h : m1 ≤ m2) : majLoss m2 c ≤ majLoss m1 c := by
  unfold majLoss; split_ifs <;> first | omega | norm_num

lemma majLoss_compl {m c : ℕ} (hc : c ≤ m) : majLoss m (m - c) = 1 - majLoss m c := by
  unfold majLoss; split_ifs <;> first | omega | norm_num

/-- Abstract EOM configuration loss parameterized by indicator predicates `(gBad, bBad)`. -/
noncomputable def eomConfigLossOn {n : ℕ} (gBad bBad : Fin n → Bool) (Q G : Finset (Fin n)) : ℝ :=
  if G.Nonempty then
    majLoss G.card (G.filter (fun i => gBad i = true)).card
  else
    majLoss Q.card (Q.filter (fun i => bBad i = true)).card

/-- Expected EOM loss conditioned on a sampled disagreement subset `Q`. -/
noncomputable def eomSubsetLoss {n : ℕ} (gBad bBad : Fin n → Bool) (Q : Finset (Fin n)) (γ : ℝ) : ℝ :=
  ∑ G ∈ Q.powerset, γ ^ G.card * (1 - γ) ^ (Q.card - G.card) * eomConfigLossOn gBad bBad Q G

/-- Expected EOM loss over uniform `min q |D|`-subsets of `D`. -/
noncomputable def eomLossOn {n : ℕ} (D : Finset (Fin n)) (gBad bBad : Fin n → Bool)
    (q : ℕ) (γ : ℝ) : ℝ :=
  let qEff := min q D.card
  (∑ Q ∈ D.powersetCard qEff, eomSubsetLoss gBad bBad Q γ) / (Nat.choose D.card qEff : ℝ)

lemma eomConfigLoss_eq_on {n : ℕ} (S A1 B Q G : Finset (Fin n)) :
    eomConfigLoss S A1 B Q G =
      eomConfigLossOn (fun i => decide (i ∈ A1 \ B))
        (fun i => decide ((i ∈ B \ A1 ∧ i ∈ S) ∨ (i ∈ A1 \ B ∧ i ∉ S))) Q G := by
  unfold eomConfigLoss eomConfigLossOn majLoss
  simp only [decide_eq_true_eq]

lemma eomLoss_eq_on {n : ℕ} (S A1 B : Finset (Fin n)) (q : ℕ) (γ : ℝ) :
    eomLoss S A1 B q γ =
      eomLossOn (symmDiff A1 B) (fun i => decide (i ∈ A1 \ B))
        (fun i => decide ((i ∈ B \ A1 ∧ i ∈ S) ∨ (i ∈ A1 \ B ∧ i ∉ S))) q γ := by
  unfold eomLoss eomLossOn eomSubsetLoss
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun Q hQ => ?_
  have hQc : Q.card = min q (symmDiff A1 B).card := (Finset.mem_powersetCard.mp hQ).2
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [hQc, eomConfigLoss_eq_on]

lemma eomLossOn_congr {n : ℕ} {D : Finset (Fin n)} {g1 b1 g2 b2 : Fin n → Bool}
    (hg : ∀ i ∈ D, g1 i = g2 i) (hb : ∀ i ∈ D, b1 i = b2 i) (q : ℕ) (γ : ℝ) :
    eomLossOn D g1 b1 q γ = eomLossOn D g2 b2 q γ := by
  unfold eomLossOn eomSubsetLoss
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun Q hQ => ?_
  have hQD : Q ⊆ D := (Finset.mem_powersetCard.mp hQ).1
  refine Finset.sum_congr rfl fun G hG => ?_
  have hGD : G ⊆ D := Subset.trans (Finset.mem_powerset.mp hG) hQD
  congr 1
  unfold eomConfigLossOn
  by_cases hGn : G.Nonempty
  · simp only [hGn, ↓reduceIte]
    have hf : G.filter (fun i => g1 i = true) = G.filter (fun i => g2 i = true) :=
      Finset.filter_congr fun i hi => by rw [hg i (hGD hi)]
    rw [hf]
  · simp only [hGn, ↓reduceIte]
    have hf : Q.filter (fun i => b1 i = true) = Q.filter (fun i => b2 i = true) :=
      Finset.filter_congr fun i hi => by rw [hb i (hQD hi)]
    rw [hf]

lemma sum_powerset_bernstein {n : ℕ} (Q : Finset (Fin n)) (γ : ℝ) :
    ∑ G ∈ Q.powerset, γ ^ G.card * (1 - γ) ^ (Q.card - G.card) = 1 := by
  induction Q using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ G ∈ s.powerset, γ ^ G.card * (1 - γ) ^ ((insert a s).card - G.card) =
          (1 - γ) * ∑ G ∈ s.powerset, γ ^ G.card * (1 - γ) ^ (s.card - G.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun G hG => ?_
        have hGs : G.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hG)
        rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hGs, pow_succ]; ring
      have h2 : ∑ G ∈ s.powerset.image (insert a),
            γ ^ G.card * (1 - γ) ^ ((insert a s).card - G.card) =
          γ * ∑ G ∈ s.powerset, γ ^ G.card * (1 - γ) ^ (s.card - G.card) := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun G hG => ?_
          have haG : a ∉ G := fun h => ha ((Finset.mem_powerset.mp hG) h)
          rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haG,
            Nat.add_sub_add_right, pow_succ]; ring
        · intro G1 hG1 G2 hG2 heq
          have ha1 : a ∉ G1 := fun h => ha ((Finset.mem_powerset.mp hG1) h)
          have ha2 : a ∉ G2 := fun h => ha ((Finset.mem_powerset.mp hG2) h)
          rw [← Finset.erase_insert ha1, ← Finset.erase_insert ha2, heq]
      rw [h1, h2, ih]; ring
    · rw [Finset.disjoint_left]
      intro G hG1 hG2
      rcases Finset.mem_image.mp hG2 with ⟨H, _, rfl⟩
      exact ha ((Finset.mem_powerset.mp hG1) (Finset.mem_insert_self a H))

lemma eomLossOn_not {n : ℕ} (D : Finset (Fin n)) (gBad bBad : Fin n → Bool) (q : ℕ) (γ : ℝ) :
    eomLossOn D (fun i => !gBad i) (fun i => !bBad i) q γ = 1 - eomLossOn D gBad bBad q γ := by
  have hle : min q D.card ≤ D.card := Nat.min_le_right q D.card
  have hchpos : (0 : ℝ) < (Nat.choose D.card (min q D.card) : ℝ) := by
    exact_mod_cast Nat.choose_pos hle
  unfold eomLossOn
  dsimp only
  have hsub : ∀ Q ∈ D.powersetCard (min q D.card),
      eomSubsetLoss (fun i => !gBad i) (fun i => !bBad i) Q γ =
        1 - eomSubsetLoss gBad bBad Q γ := by
    intro Q _
    unfold eomSubsetLoss
    have hpt : ∀ G ∈ Q.powerset,
        eomConfigLossOn (fun i => !gBad i) (fun i => !bBad i) Q G =
          1 - eomConfigLossOn gBad bBad Q G := by
      intro G _
      unfold eomConfigLossOn
      by_cases hGn : G.Nonempty
      · simp only [hGn, ↓reduceIte]
        have hcomp : (G.filter (fun i => (!gBad i) = true)).card =
            G.card - (G.filter (fun i => gBad i = true)).card := by
          have h1 : G.filter (fun i => (!gBad i) = true) = G.filter (fun i => ¬(gBad i = true)) :=
            Finset.filter_congr fun i _ => by cases gBad i <;> simp
          have h2 := Finset.card_filter_add_card_filter_not (s := G) (p := fun i => gBad i = true)
          rw [h1]; omega
        rw [hcomp, majLoss_compl (Finset.card_filter_le _ _)]
      · simp only [hGn, ↓reduceIte]
        have hcomp : (Q.filter (fun i => (!bBad i) = true)).card =
            Q.card - (Q.filter (fun i => bBad i = true)).card := by
          have h1 : Q.filter (fun i => (!bBad i) = true) = Q.filter (fun i => ¬(bBad i = true)) :=
            Finset.filter_congr fun i _ => by cases bBad i <;> simp
          have h2 := Finset.card_filter_add_card_filter_not (s := Q) (p := fun i => bBad i = true)
          rw [h1]; omega
        rw [hcomp, majLoss_compl (Finset.card_filter_le _ _)]
    calc
      ∑ G ∈ Q.powerset, γ ^ G.card * (1 - γ) ^ (Q.card - G.card) *
          eomConfigLossOn (fun i => !gBad i) (fun i => !bBad i) Q G
          = ∑ G ∈ Q.powerset, (γ ^ G.card * (1 - γ) ^ (Q.card - G.card) -
              γ ^ G.card * (1 - γ) ^ (Q.card - G.card) * eomConfigLossOn gBad bBad Q G) := by
            refine Finset.sum_congr rfl fun G hG => by rw [hpt G hG]; ring
      _ = (∑ G ∈ Q.powerset, γ ^ G.card * (1 - γ) ^ (Q.card - G.card)) -
            ∑ G ∈ Q.powerset, γ ^ G.card * (1 - γ) ^ (Q.card - G.card) *
              eomConfigLossOn gBad bBad Q G := Finset.sum_sub_distrib _ _
      _ = 1 - eomSubsetLoss gBad bBad Q γ := by rw [sum_powerset_bernstein]; rfl
  rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_powersetCard,
    nsmul_eq_mul, mul_one, sub_div, div_self (ne_of_gt hchpos)]

/-- Replacing any element `y ∉ R` by a Pure-Win element `x ∉ R` does not increase `eomSubsetLoss`. -/
lemma eomSubsetLoss_insert_le_insert {n : ℕ} {gBad bBad : Fin n → Bool}
    {R : Finset (Fin n)} {x y : Fin n} (hxR : x ∉ R) (hyR : y ∉ R)
    (hgx : gBad x = false) (hbx : bBad x = false)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    eomSubsetLoss gBad bBad (insert x R) γ ≤ eomSubsetLoss gBad bBad (insert y R) γ := by
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  unfold eomSubsetLoss
  have hsplit : ∀ (z : Fin n), z ∉ R →
      ∑ G ∈ (insert z R).powerset, γ ^ G.card * (1 - γ) ^ ((insert z R).card - G.card) *
          eomConfigLossOn gBad bBad (insert z R) G =
      ∑ H ∈ R.powerset,
        (γ ^ H.card * (1 - γ) ^ (R.card + 1 - H.card) * eomConfigLossOn gBad bBad (insert z R) H +
         γ ^ (H.card + 1) * (1 - γ) ^ (R.card - H.card) *
           eomConfigLossOn gBad bBad (insert z R) (insert z H)) := by
    intro z hzR
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image, ← Finset.sum_add_distrib]
    · refine Finset.sum_congr rfl fun H hH => ?_
      have hzH : z ∉ H := fun h => hzR ((Finset.mem_powerset.mp hH) h)
      rw [Finset.card_insert_of_notMem hzR, Finset.card_insert_of_notMem hzH, Nat.add_sub_add_right]
    · intro H1 hH1 H2 hH2 heq
      have hz1 : z ∉ H1 := fun h => hzR ((Finset.mem_powerset.mp hH1) h)
      have hz2 : z ∉ H2 := fun h => hzR ((Finset.mem_powerset.mp hH2) h)
      rw [← Finset.erase_insert hz1, ← Finset.erase_insert hz2, heq]
    · rw [Finset.disjoint_left]
      intro G hG1 hG2
      rcases Finset.mem_image.mp hG2 with ⟨H, _, rfl⟩
      exact hzR ((Finset.mem_powerset.mp hG1) (Finset.mem_insert_self z H))
  rw [hsplit x hxR, hsplit y hyR]
  refine Finset.sum_le_sum fun H hH => add_le_add ?_ ?_
  · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pow_nonneg hγ0 _) (pow_nonneg h1γ _))
    unfold eomConfigLossOn
    by_cases hHn : H.Nonempty
    · simp [hHn]
    · simp only [hHn, ↓reduceIte, Finset.card_insert_of_notMem hxR, Finset.card_insert_of_notMem hyR]
      refine majLoss_mono_c ?_
      have hfx : ((insert x R).filter (fun i => bBad i = true)).card =
          (R.filter (fun i => bBad i = true)).card := by
        rw [Finset.filter_insert]; simp [hbx]
      have hfy : (R.filter (fun i => bBad i = true)).card ≤
          ((insert y R).filter (fun i => bBad i = true)).card := by
        rw [Finset.filter_insert]; split_ifs
        · rw [Finset.card_insert_of_notMem (fun h => hyR (Finset.mem_filter.mp h).1)]; omega
        · exact le_rfl
      omega
  · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pow_nonneg hγ0 _) (pow_nonneg h1γ _))
    have hxH : x ∉ H := fun h => hxR ((Finset.mem_powerset.mp hH) h)
    have hyH : y ∉ H := fun h => hyR ((Finset.mem_powerset.mp hH) h)
    unfold eomConfigLossOn
    simp only [Finset.insert_nonempty, ↓reduceIte, Finset.card_insert_of_notMem hxH,
      Finset.card_insert_of_notMem hyH]
    refine majLoss_mono_c ?_
    have hfx : ((insert x H).filter (fun i => gBad i = true)).card =
        (H.filter (fun i => gBad i = true)).card := by
      rw [Finset.filter_insert]; simp [hgx]
    have hfy : (H.filter (fun i => gBad i = true)).card ≤
        ((insert y H).filter (fun i => gBad i = true)).card := by
      rw [Finset.filter_insert]; split_ifs
      · rw [Finset.card_insert_of_notMem (fun h => hyH (Finset.mem_filter.mp h).1)]; omega
      · exact le_rfl
    omega

/-- Adding a Pure-Win element `x ∉ D` to `D` decreases `eomSubsetLoss` when sampling the full set. -/
lemma eomSubsetLoss_insert_pureWin_le {n : ℕ} {gBad bBad : Fin n → Bool}
    {D : Finset (Fin n)} {x : Fin n} (hxD : x ∉ D)
    (hgx : gBad x = false) (hbx : bBad x = false)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    eomSubsetLoss gBad bBad (insert x D) γ ≤ eomSubsetLoss gBad bBad D γ := by
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  unfold eomSubsetLoss
  rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image, ← Finset.sum_add_distrib]
  · refine Finset.sum_le_sum fun G hG => ?_
    have hxG : x ∉ G := fun h => hxD ((Finset.mem_powerset.mp hG) h)
    have hGD : G.card ≤ D.card := Finset.card_le_card (Finset.mem_powerset.mp hG)
    rw [Finset.card_insert_of_notMem hxD, Finset.card_insert_of_notMem hxG,
      Nat.add_sub_add_right, Nat.succ_sub hGD, pow_succ, pow_succ]
    have hno : eomConfigLossOn gBad bBad (insert x D) G ≤ eomConfigLossOn gBad bBad D G := by
      unfold eomConfigLossOn
      by_cases hGn : G.Nonempty
      · simp [hGn]
      · simp only [hGn, ↓reduceIte, Finset.card_insert_of_notMem hxD]
        have hfx : ((insert x D).filter (fun i => bBad i = true)).card =
            (D.filter (fun i => bBad i = true)).card := by
          rw [Finset.filter_insert]; simp [hbx]
        rw [hfx]
        exact majLoss_anti_m (Nat.le_succ _)
    have hyes : eomConfigLossOn gBad bBad (insert x D) (insert x G) ≤
        eomConfigLossOn gBad bBad D G := by
      unfold eomConfigLossOn
      by_cases hGn : G.Nonempty
      · simp only [Finset.insert_nonempty, hGn, ↓reduceIte, Finset.card_insert_of_notMem hxG]
        have hfx : ((insert x G).filter (fun i => gBad i = true)).card =
            (G.filter (fun i => gBad i = true)).card := by
          rw [Finset.filter_insert]; simp [hgx]
        rw [hfx]
        exact majLoss_anti_m (Nat.le_succ _)
      · simp only [Finset.insert_nonempty, hGn, ↓reduceIte]
        have hG0 : G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hGn
        subst hG0
        have hfx : ((insert x (∅ : Finset (Fin n))).filter (fun i => gBad i = true)).card = 0 := by
          simp [hgx]
        have h0 : majLoss (insert x (∅ : Finset (Fin n))).card
            ((insert x (∅ : Finset (Fin n))).filter (fun i => gBad i = true)).card = 0 := by
          rw [hfx, Finset.card_insert_of_notMem (Finset.notMem_empty x), Finset.card_empty]
          unfold majLoss; norm_num
        rw [h0]
        exact majLoss_nonneg _ _
    have hwt : 0 ≤ γ ^ G.card * (1 - γ) ^ (D.card - G.card) :=
      mul_nonneg (pow_nonneg hγ0 _) (pow_nonneg h1γ _)
    have h1 := mul_le_mul_of_nonneg_left hno (mul_nonneg hwt h1γ)
    have h2 := mul_le_mul_of_nonneg_left hyes (mul_nonneg hwt hγ0)
    linarith
  · intro G1 hG1 G2 hG2 heq
    have hx1 : x ∉ G1 := fun h => hxD ((Finset.mem_powerset.mp hG1) h)
    have hx2 : x ∉ G2 := fun h => hxD ((Finset.mem_powerset.mp hG2) h)
    rw [← Finset.erase_insert hx1, ← Finset.erase_insert hx2, heq]
  · rw [Finset.disjoint_left]
    intro G hG1 hG2
    rcases Finset.mem_image.mp hG2 with ⟨H, _, rfl⟩
    exact hxD ((Finset.mem_powerset.mp hG1) (Finset.mem_insert_self x H))

/-- 1-element Pure-Win monotonicity of `eomLossOn` for all `q ≥ 1` and `γ ∈ [0, 1]`. -/
theorem eomLossOn_insert_pureWin {n : ℕ} {D : Finset (Fin n)} {x : Fin n}
    {gBad bBad : Fin n → Bool} (hxD : x ∉ D) (hgx : gBad x = false) (hbx : bBad x = false)
    {q : ℕ} (hq : 1 ≤ q) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    eomLossOn (insert x D) gBad bBad q γ ≤ eomLossOn D gBad bBad q γ := by
  by_cases hqD : q ≤ D.card
  · -- Case 1: q ≤ |D|, so qEff = q on both D and insert x D
    have hqD' : q ≤ (insert x D).card := by rw [Finset.card_insert_of_notMem hxD]; omega
    unfold eomLossOn
    rw [min_eq_left hqD, min_eq_left hqD', Finset.card_insert_of_notMem hxD]
    have hch1 : (0 : ℝ) < (Nat.choose (D.card + 1) q : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hch0 : (0 : ℝ) < (Nat.choose D.card q : ℝ) := by exact_mod_cast Nat.choose_pos hqD
    rw [div_le_div_iff₀ hch1 hch0]
    have hpart : (insert x D).powersetCard q =
        D.powersetCard q ∪ (D.powersetCard (q - 1)).image (insert x) := by
      ext Q
      simp only [Finset.mem_powersetCard, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hQsub, hQc⟩
        by_cases hxQ : x ∈ Q
        · right
          refine ⟨Q.erase x, ⟨?_, ?_⟩, Finset.insert_erase hxQ⟩
          · intro i hi
            rcases Finset.mem_insert.mp (hQsub (Finset.mem_erase.mp hi).2) with rfl | hiD
            · exact absurd rfl (Finset.mem_erase.mp hi).1
            · exact hiD
          · rw [Finset.card_erase_of_mem hxQ, hQc]
        · left
          refine ⟨fun i hi => ?_, hQc⟩
          rcases Finset.mem_insert.mp (hQsub hi) with rfl | hiD
          · exact absurd hi hxQ
          · exact hiD
      · rintro (⟨hQD, hQc⟩ | ⟨R, ⟨hRD, hRc⟩, rfl⟩)
        · exact ⟨Subset.trans hQD (Finset.subset_insert x D), hQc⟩
        · have hxR : x ∉ R := fun h => hxD (hRD h)
          exact ⟨Finset.insert_subset_insert x hRD, by rw [Finset.card_insert_of_notMem hxR, hRc]; omega⟩
    have hdisj : Disjoint (D.powersetCard q) ((D.powersetCard (q - 1)).image (insert x)) := by
      rw [Finset.disjoint_left]
      intro Q hQ1 hQ2
      rcases Finset.mem_image.mp hQ2 with ⟨R, _, rfl⟩
      exact hxD ((Finset.mem_powersetCard.mp hQ1).1 (Finset.mem_insert_self x R))
    have hsumSplit : ∑ Q ∈ (insert x D).powersetCard q, eomSubsetLoss gBad bBad Q γ =
        (∑ Q ∈ D.powersetCard q, eomSubsetLoss gBad bBad Q γ) +
        ∑ R ∈ D.powersetCard (q - 1), eomSubsetLoss gBad bBad (insert x R) γ := by
      rw [hpart, Finset.sum_union hdisj, Finset.sum_image]
      intro R1 hR1 R2 hR2 heq
      have hx1 : x ∉ R1 := fun h => hxD ((Finset.mem_powersetCard.mp hR1).1 h)
      have hx2 : x ∉ R2 := fun h => hxD ((Finset.mem_powersetCard.mp hR2).1 h)
      rw [← Finset.erase_insert hx1, ← Finset.erase_insert hx2, heq]
    have hpascal : (Nat.choose (D.card + 1) q : ℝ) =
        (Nat.choose D.card q : ℝ) + (Nat.choose D.card (q - 1) : ℝ) := by
      cases q with
      | zero => omega
      | succ q' => simp only [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.cast_add]; ring
    rw [hsumSplit, hpascal]
    -- Double-counting: (|D| + 1 - q) * ∑_R L(insert x R) ≤ q * ∑_Q L(Q)
    have hdc : ((D.card + 1 - q : ℕ) : ℝ) *
          (∑ R ∈ D.powersetCard (q - 1), eomSubsetLoss gBad bBad (insert x R) γ) ≤
        (q : ℝ) * (∑ Q ∈ D.powersetCard q, eomSubsetLoss gBad bBad Q γ) := by
      have hlhs : ((D.card + 1 - q : ℕ) : ℝ) *
            (∑ R ∈ D.powersetCard (q - 1), eomSubsetLoss gBad bBad (insert x R) γ) =
          ∑ R ∈ D.powersetCard (q - 1), ∑ _y ∈ D \ R, eomSubsetLoss gBad bBad (insert x R) γ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun R hR => ?_
        rcases Finset.mem_powersetCard.mp hR with ⟨hRD, hRc⟩
        have hsd : (D \ R).card = D.card + 1 - q := by
          have := Finset.card_sdiff_add_card_eq_card hRD; omega
        rw [Finset.sum_const, hsd, nsmul_eq_mul]
      have hrhs : (q : ℝ) * (∑ Q ∈ D.powersetCard q, eomSubsetLoss gBad bBad Q γ) =
          ∑ R ∈ D.powersetCard (q - 1), ∑ y ∈ D \ R, eomSubsetLoss gBad bBad (insert y R) γ := by
        have h1 : (q : ℝ) * (∑ Q ∈ D.powersetCard q, eomSubsetLoss gBad bBad Q γ) =
            ∑ Q ∈ D.powersetCard q, ∑ _y ∈ Q, eomSubsetLoss gBad bBad Q γ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun Q hQ => ?_
          rw [Finset.sum_const, (Finset.mem_powersetCard.mp hQ).2, nsmul_eq_mul]
        rw [h1, Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
        · rintro ⟨Q, y⟩ hp
          rcases Finset.mem_sigma.mp hp with ⟨hQm, hyQ⟩
          rcases Finset.mem_powersetCard.mp hQm with ⟨hQD, hQc⟩
          exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Subset.trans (Finset.erase_subset y Q) hQD, by rw [Finset.card_erase_of_mem hyQ, hQc]⟩,
            Finset.mem_sdiff.mpr ⟨hQD hyQ, Finset.notMem_erase y Q⟩⟩
        · rintro ⟨Q1, y1⟩ hp1 ⟨Q2, y2⟩ hp2 heq
          have hy1 : y1 ∈ Q1 := (Finset.mem_sigma.mp hp1).2
          have hy2 : y2 ∈ Q2 := (Finset.mem_sigma.mp hp2).2
          have heq' := Sigma.mk.inj_iff.mp heq
          have hQeq : Q1.erase y1 = Q2.erase y2 := heq'.1
          have hyeq : y1 = y2 := eq_of_heq heq'.2
          subst hyeq
          have : Q1 = Q2 := by rw [← Finset.insert_erase hy1, ← Finset.insert_erase hy2, hQeq]
          subst this; rfl
        · rintro ⟨R, y⟩ hp
          rcases Finset.mem_sigma.mp hp with ⟨hRm, hyDR⟩
          rcases Finset.mem_powersetCard.mp hRm with ⟨hRD, hRc⟩
          have hyD : y ∈ D := (Finset.mem_sdiff.mp hyDR).1
          have hyR : y ∉ R := (Finset.mem_sdiff.mp hyDR).2
          refine ⟨⟨insert y R, y⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.insert_subset hyD hRD, by rw [Finset.card_insert_of_notMem hyR, hRc]; omega⟩,
            Finset.mem_insert_self y R⟩, ?_⟩
          simp [Finset.erase_insert hyR]
        · rintro ⟨Q, y⟩ hp
          have hyQ : y ∈ Q := (Finset.mem_sigma.mp hp).2
          simp [Finset.insert_erase hyQ]
      rw [hlhs, hrhs]
      refine Finset.sum_le_sum fun R hR => Finset.sum_le_sum fun y hy => ?_
      have hxR : x ∉ R := fun h => hxD ((Finset.mem_powersetCard.mp hR).1 h)
      have hyR : y ∉ R := (Finset.mem_sdiff.mp hy).2
      exact eomSubsetLoss_insert_le_insert hxR hyR hgx hbx hγ0 hγ1
    have hchRel : (q : ℝ) * (Nat.choose D.card q : ℝ) =
        ((D.card + 1 - q : ℕ) : ℝ) * (Nat.choose D.card (q - 1) : ℝ) := by
      cases q with
      | zero => omega
      | succ q' =>
        have hnat : (q' + 1) * Nat.choose D.card (q' + 1) =
            (D.card - q') * Nat.choose D.card q' := by
          have h1 := Nat.choose_succ_right_eq D.card q'
          linarith
        have heqsub : D.card + 1 - (q' + 1) = D.card - q' := by omega
        rw [Nat.add_sub_cancel, heqsub]
        exact_mod_cast hnat
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hchm1 : (0 : ℝ) < (Nat.choose D.card (q - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : q - 1 ≤ D.card)
    have hstep : (Nat.choose D.card q : ℝ) *
          (∑ R ∈ D.powersetCard (q - 1), eomSubsetLoss gBad bBad (insert x R) γ) ≤
        (Nat.choose D.card (q - 1) : ℝ) *
          (∑ Q ∈ D.powersetCard q, eomSubsetLoss gBad bBad Q γ) := by
      have hmul := mul_le_mul_of_nonneg_left hdc (le_of_lt hchm1)
      have h1 : (q : ℝ) * ((Nat.choose D.card q : ℝ) *
            ∑ R ∈ D.powersetCard (q - 1), eomSubsetLoss gBad bBad (insert x R) γ) ≤
          (q : ℝ) * ((Nat.choose D.card (q - 1) : ℝ) *
            ∑ Q ∈ D.powersetCard q, eomSubsetLoss gBad bBad Q γ) := by
        calc
          (q : ℝ) * ((Nat.choose D.card q : ℝ) *
              ∑ R ∈ D.powersetCard (q - 1), eomSubsetLoss gBad bBad (insert x R) γ)
              = ((q : ℝ) * (Nat.choose D.card q : ℝ)) *
                ∑ R ∈ D.powersetCard (q - 1), eomSubsetLoss gBad bBad (insert x R) γ := by ring
          _ = (Nat.choose D.card (q - 1) : ℝ) * (((D.card + 1 - q : ℕ) : ℝ) *
                ∑ R ∈ D.powersetCard (q - 1), eomSubsetLoss gBad bBad (insert x R) γ) := by
                rw [hchRel]; ring
          _ ≤ (Nat.choose D.card (q - 1) : ℝ) * ((q : ℝ) *
                ∑ Q ∈ D.powersetCard q, eomSubsetLoss gBad bBad Q γ) := hmul
          _ = _ := by ring
      exact le_of_mul_le_mul_left h1 hqpos
    linarith
  · -- Case 2: q > |D|, so min q |D| = |D| and min q (|D| + 1) = |D| + 1
    have hgt : D.card < q := Nat.lt_of_not_ge hqD
    have hle' : (insert x D).card ≤ q := by rw [Finset.card_insert_of_notMem hxD]; omega
    unfold eomLossOn
    dsimp only
    rw [min_eq_right (le_of_lt hgt), min_eq_right hle',
      Finset.powersetCard_self, Finset.powersetCard_self,
      Finset.sum_singleton, Finset.sum_singleton, Nat.choose_self, Nat.choose_self]
    simp only [Nat.cast_one, div_one]
    exact eomSubsetLoss_insert_pureWin_le hxD hgx hbx hγ0 hγ1

/-- 1-element Pure-Loss monotonicity of `eomLossOn` (dual of `eomLossOn_insert_pureWin`). -/
theorem eomLossOn_insert_pureLoss {n : ℕ} {D : Finset (Fin n)} {x : Fin n}
    {gBad bBad : Fin n → Bool} (hxD : x ∉ D) (hgx : gBad x = true) (hbx : bBad x = true)
    {q : ℕ} (hq : 1 ≤ q) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    eomLossOn D gBad bBad q γ ≤ eomLossOn (insert x D) gBad bBad q γ := by
  have h := eomLossOn_insert_pureWin (gBad := fun i => !gBad i) (bBad := fun i => !bBad i)
    hxD (by simp [hgx]) (by simp [hbx]) hq hγ0 hγ1
  rw [eomLossOn_not, eomLossOn_not] at h
  linarith

/-- Unconditional dominance: dropping outside-`S` flips (`W = ∅`) and shrinking `|B|` to `d`. -/
theorem eom_dominance_reductions {n d k q : ℕ} (S A1 B : Finset (Fin n)) (γ : ℝ)
    (hSc : S.card = k) (hd : 2 * k + 1 ≤ d) (_hn : d + k ≤ n) (hq : 1 ≤ q)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (_hA1 : A1.card < d) (hB : d ≤ B.card) :
    eomLoss S (A1 ∩ S) B q γ ≤ eomLoss S A1 B q γ ∧
    ∃ B' : Finset (Fin n), B' ⊆ B ∧ B'.card = d ∧ B' ∩ S = B ∩ S ∧
      ∀ A' : Finset (Fin n), A'.card < d → eomLoss S A' B q γ ≤ eomLoss S A' B' q γ := by
  -- Step 1: single outside-S flip removal from A1 weakly decreases eomLoss
  have hdropA : ∀ (A : Finset (Fin n)) (w : Fin n), w ∈ A → w ∉ S →
      eomLoss S (A.erase w) B q γ ≤ eomLoss S A B q γ := by
    intro A w hwA hwS
    rw [eomLoss_eq_on, eomLoss_eq_on]
    by_cases hwB : w ∈ B
    · have hnot : w ∉ symmDiff A B := by
        rw [Finset.mem_symmDiff]; push Not; exact ⟨fun _ => hwB, fun _ => hwA⟩
      have hsym : symmDiff (A.erase w) B = insert w (symmDiff A B) := by
        ext i; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase]
        by_cases hiw : i = w
        · subst hiw; simp [hwA, hwB]
        · simp [hiw]
      rw [hsym]
      have hcongr : eomLossOn (symmDiff A B)
            (fun i => decide (i ∈ A.erase w \ B))
            (fun i => decide ((i ∈ B \ A.erase w ∧ i ∈ S) ∨ (i ∈ A.erase w \ B ∧ i ∉ S))) q γ =
          eomLossOn (symmDiff A B)
            (fun i => decide (i ∈ A \ B))
            (fun i => decide ((i ∈ B \ A ∧ i ∈ S) ∨ (i ∈ A \ B ∧ i ∉ S))) q γ := by
        refine eomLossOn_congr (fun i hi => ?_) (fun i hi => ?_) q γ
        · have hne : i ≠ w := fun h => hnot (h ▸ hi)
          simp [Finset.mem_sdiff, Finset.mem_erase, hne]
        · have hne : i ≠ w := fun h => hnot (h ▸ hi)
          simp [Finset.mem_sdiff, Finset.mem_erase, hne]
      rw [← hcongr]
      exact eomLossOn_insert_pureWin hnot (by simp) (by simp [hwS]) hq hγ0 hγ1
    · have hnot : w ∉ symmDiff (A.erase w) B := by
        rw [Finset.mem_symmDiff]; simp [hwB]
      have hsym : symmDiff A B = insert w (symmDiff (A.erase w) B) := by
        ext i; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase]
        by_cases hiw : i = w
        · subst hiw; simp [hwA, hwB]
        · simp [hiw]
      rw [hsym]
      have hcongr : eomLossOn (symmDiff (A.erase w) B)
            (fun i => decide (i ∈ A.erase w \ B))
            (fun i => decide ((i ∈ B \ A.erase w ∧ i ∈ S) ∨ (i ∈ A.erase w \ B ∧ i ∉ S))) q γ =
          eomLossOn (symmDiff (A.erase w) B)
            (fun i => decide (i ∈ A \ B))
            (fun i => decide ((i ∈ B \ A ∧ i ∈ S) ∨ (i ∈ A \ B ∧ i ∉ S))) q γ := by
        refine eomLossOn_congr (fun i hi => ?_) (fun i hi => ?_) q γ
        · have hne : i ≠ w := fun h => hnot (h ▸ hi)
          simp [Finset.mem_sdiff, Finset.mem_erase, hne]
        · have hne : i ≠ w := fun h => hnot (h ▸ hi)
          simp [Finset.mem_sdiff, Finset.mem_erase, hne]
      rw [hcongr]
      exact eomLossOn_insert_pureLoss hnot (by simp [hwA, hwB]) (by simp [hwA, hwB, hwS]) hq hγ0 hγ1
  -- Step 2: single outside-S removal from B weakly increases eomLoss for every A'
  have hdropB : ∀ (A' B0 : Finset (Fin n)) (w : Fin n), w ∈ B0 → w ∉ S →
      eomLoss S A' B0 q γ ≤ eomLoss S A' (B0.erase w) q γ := by
    intro A' B0 w hwB hwS
    rw [eomLoss_eq_on, eomLoss_eq_on]
    by_cases hwA : w ∈ A'
    · have hnot : w ∉ symmDiff A' B0 := by
        rw [Finset.mem_symmDiff]; push Not; exact ⟨fun _ => hwB, fun _ => hwA⟩
      have hsym : symmDiff A' (B0.erase w) = insert w (symmDiff A' B0) := by
        ext i; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase]
        by_cases hiw : i = w
        · subst hiw; simp [hwA, hwB]
        · simp [hiw]
      rw [hsym]
      have hcongr : eomLossOn (symmDiff A' B0)
            (fun i => decide (i ∈ A' \ B0))
            (fun i => decide ((i ∈ B0 \ A' ∧ i ∈ S) ∨ (i ∈ A' \ B0 ∧ i ∉ S))) q γ =
          eomLossOn (symmDiff A' B0)
            (fun i => decide (i ∈ A' \ B0.erase w))
            (fun i => decide ((i ∈ B0.erase w \ A' ∧ i ∈ S) ∨ (i ∈ A' \ B0.erase w ∧ i ∉ S))) q γ := by
        refine eomLossOn_congr (fun i hi => ?_) (fun i hi => ?_) q γ
        · have hne : i ≠ w := fun h => hnot (h ▸ hi)
          simp [Finset.mem_sdiff, Finset.mem_erase, hne]
        · have hne : i ≠ w := fun h => hnot (h ▸ hi)
          simp [Finset.mem_sdiff, Finset.mem_erase, hne]
      rw [hcongr]
      exact eomLossOn_insert_pureLoss hnot (by simp [hwA]) (by simp [hwA, hwS]) hq hγ0 hγ1
    · have hnot : w ∉ symmDiff A' (B0.erase w) := by
        rw [Finset.mem_symmDiff]; simp [hwA]
      have hsym : symmDiff A' B0 = insert w (symmDiff A' (B0.erase w)) := by
        ext i; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase]
        by_cases hiw : i = w
        · subst hiw; simp [hwA, hwB]
        · simp [hiw]
      rw [hsym]
      have hcongr : eomLossOn (symmDiff A' (B0.erase w))
            (fun i => decide (i ∈ A' \ B0))
            (fun i => decide ((i ∈ B0 \ A' ∧ i ∈ S) ∨ (i ∈ A' \ B0 ∧ i ∉ S))) q γ =
          eomLossOn (symmDiff A' (B0.erase w))
            (fun i => decide (i ∈ A' \ B0.erase w))
            (fun i => decide ((i ∈ B0.erase w \ A' ∧ i ∈ S) ∨ (i ∈ A' \ B0.erase w ∧ i ∉ S))) q γ := by
        refine eomLossOn_congr (fun i hi => ?_) (fun i hi => ?_) q γ
        · have hne : i ≠ w := fun h => hnot (h ▸ hi)
          simp [Finset.mem_sdiff, Finset.mem_erase, hne]
        · have hne : i ≠ w := fun h => hnot (h ▸ hi)
          simp [Finset.mem_sdiff, Finset.mem_erase, hne]
      rw [← hcongr]
      exact eomLossOn_insert_pureWin hnot (by simp [hwA]) (by simp [hwA, hwS]) hq hγ0 hγ1
  constructor
  · -- Induct on |A1 \ S|
    have hgen : ∀ (m : ℕ) (A : Finset (Fin n)), (A \ S).card = m →
        eomLoss S (A ∩ S) B q γ ≤ eomLoss S A B q γ := by
      intro m
      induction m with
      | zero =>
        intro A h0
        have hsub : A ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
        rw [Finset.inter_eq_left.mpr hsub]
      | succ m ih =>
        intro A hcard
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (A \ S).card)
        rcases Finset.mem_sdiff.mp hw with ⟨hwA, hwS⟩
        have hinter : A.erase w ∩ S = A ∩ S := by
          ext i; simp only [Finset.mem_inter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hiA⟩, hiS⟩ => ⟨hiA, hiS⟩,
            fun ⟨hiA, hiS⟩ => ⟨⟨fun h => hwS (h ▸ hiS), hiA⟩, hiS⟩⟩
        have hsd : (A.erase w \ S).card = m := by
          have h1 : A.erase w \ S = (A \ S).erase w := by
            ext i; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
          rw [h1, Finset.card_erase_of_mem hw, hcard]; omega
        calc
          eomLoss S (A ∩ S) B q γ = eomLoss S (A.erase w ∩ S) B q γ := by rw [hinter]
          _ ≤ eomLoss S (A.erase w) B q γ := ih (A.erase w) hsd
          _ ≤ eomLoss S A B q γ := hdropA A w hwA hwS
    exact hgen (A1 \ S).card A1 rfl
  · -- Construct B' ⊆ B with |B'| = d and B' ∩ S = B ∩ S, then induct on |B \ B'|
    have hBSle : (B ∩ S).card ≤ k := hSc ▸ Finset.card_le_card Finset.inter_subset_right
    have hsdGe : d - (B ∩ S).card ≤ (B \ S).card := by
      have h1 := Finset.card_sdiff_add_card_inter B S
      omega
    obtain ⟨U, hUsub, hUc⟩ := Finset.exists_subset_card_eq hsdGe
    let B' : Finset (Fin n) := (B ∩ S) ∪ U
    have hdisjBU : Disjoint (B ∩ S) U := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact (Finset.mem_sdiff.mp (hUsub hi2)).2 (Finset.mem_inter.mp hi1).2
    have hB'sub : B' ⊆ B := Finset.union_subset Finset.inter_subset_left
      (Subset.trans hUsub Finset.sdiff_subset)
    have hB'c : B'.card = d := by
      rw [Finset.card_union_of_disjoint hdisjBU, hUc]; omega
    have hB'inter : B' ∩ S = B ∩ S := by
      ext i
      simp only [B', Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨⟨hiB, hiS⟩ | hiU, _⟩
        · exact ⟨hiB, hiS⟩
        · exact absurd (by assumption) (Finset.mem_sdiff.mp (hUsub hiU)).2
      · rintro ⟨hiB, hiS⟩
        exact ⟨Or.inl ⟨hiB, hiS⟩, hiS⟩
    refine ⟨B', hB'sub, hB'c, hB'inter, fun A' _ => ?_⟩
    have hgen : ∀ (m : ℕ) (B0 : Finset (Fin n)), B' ⊆ B0 → B0 ∩ S = B' ∩ S → (B0 \ B').card = m →
        eomLoss S A' B0 q γ ≤ eomLoss S A' B' q γ := by
      intro m
      induction m with
      | zero =>
        intro B0 hsub _ h0
        have hsub2 : B0 ⊆ B' := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
        rw [Finset.Subset.antisymm hsub2 hsub]
      | succ m ih =>
        intro B0 hsub hint hcard
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (B0 \ B').card)
        rcases Finset.mem_sdiff.mp hw with ⟨hwB0, hwB'⟩
        have hwS : w ∉ S := by
          intro hwS
          have hw1 : w ∈ B0 ∩ S := Finset.mem_inter.mpr ⟨hwB0, hwS⟩
          rw [hint] at hw1
          exact hwB' (Finset.mem_inter.mp hw1).1
        have hsub1 : B' ⊆ B0.erase w := fun i hi =>
          Finset.mem_erase.mpr ⟨fun h => hwB' (h ▸ hi), hsub hi⟩
        have hint1 : B0.erase w ∩ S = B' ∩ S := by
          rw [← hint]
          ext i; simp only [Finset.mem_inter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hi0⟩, hiS⟩ => ⟨hi0, hiS⟩,
            fun ⟨hi0, hiS⟩ => ⟨⟨fun h => hwS (h ▸ hiS), hi0⟩, hiS⟩⟩
        have hsd1 : (B0.erase w \ B').card = m := by
          have h1 : B0.erase w \ B' = (B0 \ B').erase w := by
            ext i; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
          rw [h1, Finset.card_erase_of_mem hw, hcard]; omega
        exact le_trans (hdropB A' B0 w hwB0 hwS) (ih (B0.erase w) hsub1 hint1 hsd1)
    exact hgen (B \ B').card B hB'sub hB'inter.symm rfl

/-! ### 2. Exact 3-Partition Cell Formula & `Sym(S)` Symmetry Reduction (`MainTheorem2Spec (2a-2)`) -/

lemma card_powersetCard_inter_filter {n : ℕ} {U V : Finset (Fin n)} (hdisj : Disjoint U V)
    {m r : ℕ} (hr : r ≤ m) :
    (((U ∪ V).powersetCard m).filter (fun X => (X ∩ U).card = r)).card =
      Nat.choose U.card r * Nat.choose V.card (m - r) := by
  have hbij : (((U ∪ V).powersetCard m).filter (fun X => (X ∩ U).card = r)).card =
      ((U.powersetCard r) ×ˢ (V.powersetCard (m - r))).card := by
    refine Finset.card_bij (fun X _ => (X ∩ U, X ∩ V)) ?_ ?_ ?_
    · intro X hX
      rcases Finset.mem_filter.mp hX with ⟨hXp, hXr⟩
      rcases Finset.mem_powersetCard.mp hXp with ⟨hXsub, hXc⟩
      have hXeq : X = (X ∩ U) ∪ (X ∩ V) := by
        ext i; simp only [Finset.mem_union, Finset.mem_inter]
        exact ⟨fun hi => by rcases Finset.mem_union.mp (hXsub hi) with h1 | h2; exact Or.inl ⟨hi, h1⟩; exact Or.inr ⟨hi, h2⟩,
          fun h => by rcases h with ⟨hi, _⟩ | ⟨hi, _⟩ <;> exact hi⟩
      have hdisjX : Disjoint (X ∩ U) (X ∩ V) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj
      have hXVc : (X ∩ V).card = m - r := by
        have hsum : X.card = (X ∩ U).card + (X ∩ V).card := by
          conv_lhs => rw [hXeq]
          exact Finset.card_union_of_disjoint hdisjX
        omega
      exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hXr⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hXVc⟩⟩
    · intro X1 hX1 X2 hX2 heq
      have hsub1 : X1 ⊆ U ∪ V := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hX1).1).1
      have hsub2 : X2 ⊆ U ∪ V := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hX2).1).1
      have h1 : X1 ∩ U = X2 ∩ U := congrArg Prod.fst heq
      have h2 : X1 ∩ V = X2 ∩ V := congrArg Prod.snd heq
      ext i
      constructor
      · intro hi
        rcases Finset.mem_union.mp (hsub1 hi) with hiU | hiV
        · have : i ∈ X1 ∩ U := Finset.mem_inter.mpr ⟨hi, hiU⟩
          rw [h1] at this; exact (Finset.mem_inter.mp this).1
        · have : i ∈ X1 ∩ V := Finset.mem_inter.mpr ⟨hi, hiV⟩
          rw [h2] at this; exact (Finset.mem_inter.mp this).1
      · intro hi
        rcases Finset.mem_union.mp (hsub2 hi) with hiU | hiV
        · have : i ∈ X2 ∩ U := Finset.mem_inter.mpr ⟨hi, hiU⟩
          rw [← h1] at this; exact (Finset.mem_inter.mp this).1
        · have : i ∈ X2 ∩ V := Finset.mem_inter.mpr ⟨hi, hiV⟩
          rw [← h2] at this; exact (Finset.mem_inter.mp this).1
    · rintro ⟨A, B⟩ hAB
      rcases Finset.mem_product.mp hAB with ⟨hA, hB⟩
      rcases Finset.mem_powersetCard.mp hA with ⟨hAU, hAc⟩
      rcases Finset.mem_powersetCard.mp hB with ⟨hBV, hBc⟩
      have hdisjAB : Disjoint A B := Disjoint.mono hAU hBV hdisj
      have hAUeq : (A ∪ B) ∩ U = A := by
        ext i; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h, hiU⟩ => by rcases h with hiA | hiB; exact hiA; exact absurd hiU (Finset.disjoint_right.mp hdisj (hBV hiB)),
          fun hiA => ⟨Or.inl hiA, hAU hiA⟩⟩
      have hBVeq : (A ∪ B) ∩ V = B := by
        ext i; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h, hiV⟩ => by rcases h with hiA | hiB; exact absurd hiV (Finset.disjoint_left.mp hdisj (hAU hiA)); exact hiB,
          fun hiB => ⟨Or.inr hiB, hBV hiB⟩⟩
      refine ⟨A ∪ B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.union_subset_union hAU hBV, by rw [Finset.card_union_of_disjoint hdisjAB, hAc, hBc]; omega⟩,
        by rw [hAUeq, hAc]⟩, Prod.ext hAUeq hBVeq⟩
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]

lemma card_powersetCard_three_filter {n : ℕ} {DA DB DC : Finset (Fin n)}
    (hAB : Disjoint DA DB) (hAC : Disjoint DA DC) (hBC : Disjoint DB DC)
    {m qb qc : ℕ} (hqbc : qb + qc ≤ m) :
    (((DA ∪ DB ∪ DC).powersetCard m).filter (fun Q => (Q ∩ DB).card = qb ∧ (Q ∩ DC).card = qc)).card =
      Nat.choose DA.card (m - qb - qc) * Nat.choose DB.card qb * Nat.choose DC.card qc := by
  have hbij : (((DA ∪ DB ∪ DC).powersetCard m).filter
        (fun Q => (Q ∩ DB).card = qb ∧ (Q ∩ DC).card = qc)).card =
      (((DA.powersetCard (m - qb - qc)) ×ˢ (DB.powersetCard qb)) ×ˢ (DC.powersetCard qc)).card := by
    refine Finset.card_bij (fun Q _ => ((Q ∩ DA, Q ∩ DB), Q ∩ DC)) ?_ ?_ ?_
    · intro Q hQ
      rcases Finset.mem_filter.mp hQ with ⟨hQp, hQb, hQc⟩
      rcases Finset.mem_powersetCard.mp hQp with ⟨hQsub, hQcard⟩
      have hQeq : Q = (Q ∩ DA) ∪ (Q ∩ DB) ∪ (Q ∩ DC) := by
        ext i; simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hi
          rcases Finset.mem_union.mp (hQsub hi) with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · exact Or.inl (Or.inl ⟨hi, h1⟩)
            · exact Or.inl (Or.inr ⟨hi, h2⟩)
          · exact Or.inr ⟨hi, h3⟩
        · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
      have hd12 : Disjoint (Q ∩ DA) (Q ∩ DB) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hAB
      have hd123 : Disjoint ((Q ∩ DA) ∪ (Q ∩ DB)) (Q ∩ DC) :=
        Finset.disjoint_union_left.mpr
          ⟨Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hAC,
           Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hBC⟩
      have hQa : (Q ∩ DA).card = m - qb - qc := by
        have hsum : Q.card = (Q ∩ DA).card + (Q ∩ DB).card + (Q ∩ DC).card := by
          conv_lhs => rw [hQeq]
          rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
        omega
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hQa⟩,
         Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hQb⟩⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hQc⟩⟩
    · intro Q1 hQ1 Q2 hQ2 heq
      have hsub1 : Q1 ⊆ DA ∪ DB ∪ DC := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ1).1).1
      have hsub2 : Q2 ⊆ DA ∪ DB ∪ DC := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ2).1).1
      have hA : Q1 ∩ DA = Q2 ∩ DA := congrArg (fun p => p.1.1) heq
      have hB : Q1 ∩ DB = Q2 ∩ DB := congrArg (fun p => p.1.2) heq
      have hC : Q1 ∩ DC = Q2 ∩ DC := congrArg Prod.snd heq
      ext i
      constructor
      · intro hi
        rcases Finset.mem_union.mp (hsub1 hi) with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · have : i ∈ Q1 ∩ DA := Finset.mem_inter.mpr ⟨hi, h1⟩; rw [hA] at this; exact (Finset.mem_inter.mp this).1
          · have : i ∈ Q1 ∩ DB := Finset.mem_inter.mpr ⟨hi, h2⟩; rw [hB] at this; exact (Finset.mem_inter.mp this).1
        · have : i ∈ Q1 ∩ DC := Finset.mem_inter.mpr ⟨hi, h3⟩; rw [hC] at this; exact (Finset.mem_inter.mp this).1
      · intro hi
        rcases Finset.mem_union.mp (hsub2 hi) with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · have : i ∈ Q2 ∩ DA := Finset.mem_inter.mpr ⟨hi, h1⟩; rw [← hA] at this; exact (Finset.mem_inter.mp this).1
          · have : i ∈ Q2 ∩ DB := Finset.mem_inter.mpr ⟨hi, h2⟩; rw [← hB] at this; exact (Finset.mem_inter.mp this).1
        · have : i ∈ Q2 ∩ DC := Finset.mem_inter.mpr ⟨hi, h3⟩; rw [← hC] at this; exact (Finset.mem_inter.mp this).1
    · rintro ⟨⟨A, B⟩, C⟩ hABC
      rcases Finset.mem_product.mp hABC with ⟨hABp, hCp⟩
      rcases Finset.mem_product.mp hABp with ⟨hAp, hBp⟩
      rcases Finset.mem_powersetCard.mp hAp with ⟨hAA, hAc⟩
      rcases Finset.mem_powersetCard.mp hBp with ⟨hBB, hBc⟩
      rcases Finset.mem_powersetCard.mp hCp with ⟨hCC, hCc⟩
      have hdAB : Disjoint A B := Disjoint.mono hAA hBB hAB
      have hdABC : Disjoint (A ∪ B) C :=
        Finset.disjoint_union_left.mpr ⟨Disjoint.mono hAA hCC hAC, Disjoint.mono hBB hCC hBC⟩
      have hQA : (A ∪ B ∪ C) ∩ DA = A := by
        ext i; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨(hiA | hiB) | hiC, hiDA⟩
          · exact hiA
          · exact absurd hiDA (Finset.disjoint_right.mp hAB (hBB hiB))
          · exact absurd hiDA (Finset.disjoint_right.mp hAC (hCC hiC))
        · intro hiA; exact ⟨Or.inl (Or.inl hiA), hAA hiA⟩
      have hQB : (A ∪ B ∪ C) ∩ DB = B := by
        ext i; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨(hiA | hiB) | hiC, hiDB⟩
          · exact absurd hiDB (Finset.disjoint_left.mp hAB (hAA hiA))
          · exact hiB
          · exact absurd hiDB (Finset.disjoint_right.mp hBC (hCC hiC))
        · intro hiB; exact ⟨Or.inl (Or.inr hiB), hBB hiB⟩
      have hQC : (A ∪ B ∪ C) ∩ DC = C := by
        ext i; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨(hiA | hiB) | hiC, hiDC⟩
          · exact absurd hiDC (Finset.disjoint_left.mp hAC (hAA hiA))
          · exact absurd hiDC (Finset.disjoint_left.mp hBC (hBB hiB))
          · exact hiC
        · intro hiC; exact ⟨Or.inr hiC, hCC hiC⟩
      refine ⟨A ∪ B ∪ C, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.union_subset_union (Finset.union_subset_union hAA hBB) hCC,
         by rw [Finset.card_union_of_disjoint hdABC, Finset.card_union_of_disjoint hdAB, hAc, hBc, hCc]; omega⟩,
        ⟨by rw [hQB, hBc], by rw [hQC, hCc]⟩⟩, Prod.ext (Prod.ext hQA hQB) hQC⟩
  rw [hbij, Finset.card_product, Finset.card_product,
    Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_powersetCard]

/-- Exact evaluation of `eomSubsetLoss` on a 3-partition `Q ⊆ DA ⊔ DB ⊔ DC`. -/
lemma eomSubsetLoss_three_partition {n : ℕ} {DA DB DC Q : Finset (Fin n)}
    (hAB : Disjoint DA DB) (hAC : Disjoint DA DC) (hBC : Disjoint DB DC)
    (hQsub : Q ⊆ DA ∪ DB ∪ DC) {gBad bBad : Fin n → Bool}
    (hgA : ∀ i ∈ DA, gBad i = false) (hbA : ∀ i ∈ DA, bBad i = false)
    (hgB : ∀ i ∈ DB, gBad i = false) (hbB : ∀ i ∈ DB, bBad i = true)
    (hgC : ∀ i ∈ DC, gBad i = true) (hbC : ∀ i ∈ DC, bBad i = false) (γ : ℝ) :
    let qa := (Q ∩ DA).card
    let qb := (Q ∩ DB).card
    let qc := (Q ∩ DC).card
    eomSubsetLoss gBad bBad Q γ =
      (1 - γ) ^ (qa + qb + qc) * eomBaseLoss qb qa qc +
        ∑ gc ∈ Finset.Icc 1 qc, ((Nat.choose qc gc : ℕ) : ℝ) * γ ^ gc * (1 - γ) ^ (qc - gc) *
          ∑ gab ∈ Finset.range (qa + qb + 1),
            ((Nat.choose (qa + qb) gab : ℕ) : ℝ) * γ ^ gab * (1 - γ) ^ (qa + qb - gab) *
              eomGoldLoss gc gab := by
  dsimp only
  set QA := Q ∩ DA
  set QB := Q ∩ DB
  set QC := Q ∩ DC
  set QAB := QA ∪ QB
  have hdAB : Disjoint QA QB := Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hAB
  have hdABC : Disjoint QAB QC :=
    Finset.disjoint_union_left.mpr
      ⟨Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hAC,
       Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hBC⟩
  have hQeq : Q = QAB ∪ QC := by
    ext i; simp only [QAB, QA, QB, QC, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hi
      rcases Finset.mem_union.mp (hQsub hi) with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact Or.inl (Or.inl ⟨hi, h1⟩)
        · exact Or.inl (Or.inr ⟨hi, h2⟩)
      · exact Or.inr ⟨hi, h3⟩
    · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
  have hQABc : QAB.card = QA.card + QB.card := Finset.card_union_of_disjoint hdAB
  have hQc : Q.card = QA.card + QB.card + QC.card := by
    rw [hQeq, Finset.card_union_of_disjoint hdABC, hQABc]
  -- Reindex Q.powerset via QC.powerset ×ˢ QAB.powerset
  have hpowSum : eomSubsetLoss gBad bBad Q γ =
      ∑ GC ∈ QC.powerset, ∑ GAB ∈ QAB.powerset,
        γ ^ (GC.card + GAB.card) * (1 - γ) ^ (Q.card - (GC.card + GAB.card)) *
          eomConfigLossOn gBad bBad Q (GC ∪ GAB) := by
    unfold eomSubsetLoss
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun G _ => (G ∩ QC, G ∩ QAB)) ?_ ?_ ?_ ?_
    · intro G hG
      exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_powerset.mpr Finset.inter_subset_right⟩
    · intro G1 hG1 G2 hG2 heq
      have h1 : G1 ∩ QC = G2 ∩ QC := congrArg Prod.fst heq
      have h2 : G1 ∩ QAB = G2 ∩ QAB := congrArg Prod.snd heq
      have hs1 : G1 ⊆ QAB ∪ QC := hQeq ▸ Finset.mem_powerset.mp hG1
      have hs2 : G2 ⊆ QAB ∪ QC := hQeq ▸ Finset.mem_powerset.mp hG2
      ext i
      constructor
      · intro hi
        rcases Finset.mem_union.mp (hs1 hi) with h1' | h2'
        · have : i ∈ G1 ∩ QAB := Finset.mem_inter.mpr ⟨hi, h1'⟩; rw [h2] at this; exact (Finset.mem_inter.mp this).1
        · have : i ∈ G1 ∩ QC := Finset.mem_inter.mpr ⟨hi, h2'⟩; rw [h1] at this; exact (Finset.mem_inter.mp this).1
      · intro hi
        rcases Finset.mem_union.mp (hs2 hi) with h1' | h2'
        · have : i ∈ G2 ∩ QAB := Finset.mem_inter.mpr ⟨hi, h1'⟩; rw [← h2] at this; exact (Finset.mem_inter.mp this).1
        · have : i ∈ G2 ∩ QC := Finset.mem_inter.mpr ⟨hi, h2'⟩; rw [← h1] at this; exact (Finset.mem_inter.mp this).1
    · rintro ⟨GC, GAB⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hGC, hGAB⟩
      have hGCs : GC ⊆ QC := Finset.mem_powerset.mp hGC
      have hGABs : GAB ⊆ QAB := Finset.mem_powerset.mp hGAB
      have hdis : Disjoint GC GAB := Disjoint.mono hGCs hGABs hdABC.symm
      refine ⟨GC ∪ GAB, Finset.mem_powerset.mpr
        (by rw [hQeq, Finset.union_comm QAB QC]; exact Finset.union_subset_union hGCs hGABs),
        Prod.ext ?_ ?_⟩
      · ext i; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h, hiC⟩ => by rcases h with hi1 | hi2; exact hi1; exact absurd hiC (Finset.disjoint_left.mp hdABC (hGABs hi2)),
          fun hi1 => ⟨Or.inl hi1, hGCs hi1⟩⟩
      · ext i; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h, hiAB⟩ => by rcases h with hi1 | hi2; exact absurd hiAB (Finset.disjoint_right.mp hdABC (hGCs hi1)); exact hi2,
          fun hi2 => ⟨Or.inr hi2, hGABs hi2⟩⟩
    · intro G hG
      have hGsub : G ⊆ QAB ∪ QC := hQeq ▸ Finset.mem_powerset.mp hG
      have hGeq : G = (G ∩ QC) ∪ (G ∩ QAB) := by
        ext i; simp only [Finset.mem_union, Finset.mem_inter]
        exact ⟨fun hi => by rcases Finset.mem_union.mp (hGsub hi) with h1 | h2; exact Or.inr ⟨hi, h1⟩; exact Or.inl ⟨hi, h2⟩,
          fun h => by rcases h with ⟨hi, _⟩ | ⟨hi, _⟩ <;> exact hi⟩
      have hdis : Disjoint (G ∩ QC) (G ∩ QAB) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdABC.symm
      have hGc : G.card = (G ∩ QC).card + (G ∩ QAB).card := by
        conv_lhs => rw [hGeq]
        exact Finset.card_union_of_disjoint hdis
      dsimp only
      rw [hGc]
      congr 2
  rw [hpowSum, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset QC)]
  congr 1
  · -- GC = ∅ term: only GAB = ∅ contributes (eomBaseLoss)
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset QAB)]
    have hrest : ∑ GAB ∈ QAB.powerset.erase ∅,
        γ ^ ((∅ : Finset (Fin n)).card + GAB.card) *
          (1 - γ) ^ (Q.card - ((∅ : Finset (Fin n)).card + GAB.card)) *
          eomConfigLossOn gBad bBad Q (∅ ∪ GAB) = 0 := by
      refine Finset.sum_eq_zero fun GAB hGAB => ?_
      have hne : GAB ≠ ∅ := (Finset.mem_erase.mp hGAB).1
      have hGn : GAB.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      have hGsub : GAB ⊆ QAB := Finset.mem_powerset.mp (Finset.mem_erase.mp hGAB).2
      have hf0 : (GAB.filter (fun i => gBad i = true)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi
        rcases Finset.mem_union.mp (hGsub hi) with hiA | hiB
        · simp [hgA i (Finset.mem_inter.mp hiA).2]
        · simp [hgB i (Finset.mem_inter.mp hiB).2]
      have hcfg : eomConfigLossOn gBad bBad Q (∅ ∪ GAB) = 0 := by
        simp only [Finset.empty_union, eomConfigLossOn, hGn, ↓reduceIte, hf0, majLoss]
        have hpos : 0 < GAB.card := Finset.card_pos.mpr hGn
        split_ifs <;> first | rfl | omega
      rw [hcfg, mul_zero]
    rw [hrest, add_zero]
    have hqb : (Q.filter (fun i => bBad i = true)).card = QB.card := by
      congr 1
      ext i; simp only [QB, Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨hiQ, hbi⟩
        rcases Finset.mem_union.mp (hQsub hiQ) with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · exact absurd hbi (by simp [hbA i h1])
          · exact ⟨hiQ, h2⟩
        · exact absurd hbi (by simp [hbC i h3])
      · rintro ⟨hiQ, hiB⟩; exact ⟨hiQ, hbB i hiB⟩
    have hbase : eomConfigLossOn gBad bBad Q (∅ ∪ ∅) = eomBaseLoss QB.card QA.card QC.card := by
      simp only [Finset.empty_union, eomConfigLossOn, Finset.not_nonempty_empty, ↓reduceIte, hqb,
        hQc, majLoss, eomBaseLoss]
      split_ifs <;> try rfl
      all_goals omega
    rw [hbase, hQc]; simp
  · -- GC ≠ ∅ sum: group by gc = GC.card ∈ Icc 1 qc and gab = GAB.card ∈ range (qa + qb + 1)
    have hinner : ∀ GC ∈ QC.powerset.erase ∅,
        ∑ GAB ∈ QAB.powerset,
          γ ^ (GC.card + GAB.card) * (1 - γ) ^ (Q.card - (GC.card + GAB.card)) *
            eomConfigLossOn gBad bBad Q (GC ∪ GAB) =
        γ ^ GC.card * (1 - γ) ^ (QC.card - GC.card) *
          ∑ gab ∈ Finset.range (QA.card + QB.card + 1),
            ((Nat.choose (QA.card + QB.card) gab : ℕ) : ℝ) * γ ^ gab *
              (1 - γ) ^ (QA.card + QB.card - gab) * eomGoldLoss GC.card gab := by
      intro GC hGC
      have hGCne : GC ≠ ∅ := (Finset.mem_erase.mp hGC).1
      have hGCs : GC ⊆ QC := Finset.mem_powerset.mp (Finset.mem_erase.mp hGC).2
      have hGCle : GC.card ≤ QC.card := Finset.card_le_card hGCs
      have hGCpos : GC.Nonempty := Finset.nonempty_iff_ne_empty.mpr hGCne
      have hterm : ∀ GAB ∈ QAB.powerset,
          γ ^ (GC.card + GAB.card) * (1 - γ) ^ (Q.card - (GC.card + GAB.card)) *
            eomConfigLossOn gBad bBad Q (GC ∪ GAB) =
          (γ ^ GC.card * (1 - γ) ^ (QC.card - GC.card)) *
            (γ ^ GAB.card * (1 - γ) ^ (QA.card + QB.card - GAB.card) *
              eomGoldLoss GC.card GAB.card) := by
        intro GAB hGAB
        have hGABs : GAB ⊆ QAB := Finset.mem_powerset.mp hGAB
        have hGABle : GAB.card ≤ QA.card + QB.card := hQABc ▸ Finset.card_le_card hGABs
        have hdis : Disjoint GC GAB := Disjoint.mono hGCs hGABs hdABC.symm
        have hne : (GC ∪ GAB).Nonempty := hGCpos.mono Finset.subset_union_left
        have hfilt : (GC ∪ GAB).filter (fun i => gBad i = true) = GC := by
          ext i; simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hiC | hiAB, hgi⟩
            · exact hiC
            · rcases Finset.mem_union.mp (hGABs hiAB) with hiA | hiB
              · exact absurd hgi (by simp [hgA i (Finset.mem_inter.mp hiA).2])
              · exact absurd hgi (by simp [hgB i (Finset.mem_inter.mp hiB).2])
          · intro hiC; exact ⟨Or.inl hiC, hgC i (Finset.mem_inter.mp (hGCs hiC)).2⟩
        have hcfg : eomConfigLossOn gBad bBad Q (GC ∪ GAB) = eomGoldLoss GC.card GAB.card := by
          simp only [eomConfigLossOn, hne, ↓reduceIte, hfilt, Finset.card_union_of_disjoint hdis,
            majLoss, eomGoldLoss]
          split_ifs <;> try rfl
          all_goals omega
        have hexp : Q.card - (GC.card + GAB.card) = (QC.card - GC.card) + (QA.card + QB.card - GAB.card) := by
          omega
        rw [hcfg, hexp, pow_add, pow_add]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      congr 1
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := QAB.powerset) (t := Finset.range (QA.card + QB.card + 1)) (g := Finset.card)
        (f := fun GAB => γ ^ GAB.card * (1 - γ) ^ (QA.card + QB.card - GAB.card) *
          eomGoldLoss GC.card GAB.card)
        (fun GAB hGAB => Finset.mem_range.mpr (Nat.lt_succ_of_le (hQABc ▸ Finset.card_le_card (Finset.mem_powerset.mp hGAB))))
      rw [← hfib]
      refine Finset.sum_congr rfl fun gab _ => ?_
      have hfilt : QAB.powerset.filter (fun GAB => GAB.card = gab) = QAB.powersetCard gab := by
        ext GAB; simp [Finset.mem_powersetCard]
      rw [hfilt]
      have hconst : ∀ GAB ∈ QAB.powersetCard gab,
          γ ^ GAB.card * (1 - γ) ^ (QA.card + QB.card - GAB.card) * eomGoldLoss GC.card GAB.card =
          γ ^ gab * (1 - γ) ^ (QA.card + QB.card - gab) * eomGoldLoss GC.card gab :=
        fun GAB hGAB => by rw [(Finset.mem_powersetCard.mp hGAB).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, hQABc,
        nsmul_eq_mul]; ring
    rw [Finset.sum_congr rfl hinner]
    have hfibC := Finset.sum_fiberwise_of_maps_to
      (s := QC.powerset.erase ∅) (t := Finset.Icc 1 QC.card) (g := Finset.card)
      (f := fun GC => γ ^ GC.card * (1 - γ) ^ (QC.card - GC.card) *
        ∑ gab ∈ Finset.range (QA.card + QB.card + 1),
          ((Nat.choose (QA.card + QB.card) gab : ℕ) : ℝ) * γ ^ gab *
            (1 - γ) ^ (QA.card + QB.card - gab) * eomGoldLoss GC.card gab)
      (fun GC hGC => Finset.mem_Icc.mpr
        ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hGC).1),
         Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_erase.mp hGC).2)⟩)
    rw [← hfibC]
    refine Finset.sum_congr rfl fun gc hgc => ?_
    have hgc1 : 1 ≤ gc := (Finset.mem_Icc.mp hgc).1
    have hfilt : (QC.powerset.erase ∅).filter (fun GC => GC.card = gc) = QC.powersetCard gc := by
      ext GC
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨_, hsub⟩, hcard⟩; exact ⟨hsub, hcard⟩
      · rintro ⟨hsub, hcard⟩
        exact ⟨⟨fun h => by rw [h, Finset.card_empty] at hcard; omega, hsub⟩, hcard⟩
    rw [hfilt]
    have hconst : ∀ GC ∈ QC.powersetCard gc,
        γ ^ GC.card * (1 - γ) ^ (QC.card - GC.card) *
          ∑ gab ∈ Finset.range (QA.card + QB.card + 1),
            ((Nat.choose (QA.card + QB.card) gab : ℕ) : ℝ) * γ ^ gab *
              (1 - γ) ^ (QA.card + QB.card - gab) * eomGoldLoss GC.card gab =
        γ ^ gc * (1 - γ) ^ (QC.card - gc) *
          ∑ gab ∈ Finset.range (QA.card + QB.card + 1),
            ((Nat.choose (QA.card + QB.card) gab : ℕ) : ℝ) * γ ^ gab *
              (1 - γ) ^ (QA.card + QB.card - gab) * eomGoldLoss gc gab :=
      fun GC hGC => by rw [(Finset.mem_powersetCard.mp hGC).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]; ring

/-- For any `A1 ⊆ S`, `eomLoss S A1 B q γ` equals the exact combinatorial `eomCellLoss`. -/
theorem eomLoss_eq_eomCellLoss {n d j t r : ℕ} {S A1 B : Finset (Fin n)} (q : ℕ) (γ : ℝ)
    (hA1S : A1 ⊆ S) (hBc : B.card = d) (hBSc : (B ∩ S).card = t)
    (hA1c : A1.card = j) (hrc : (A1 ∩ B).card = r) :
    eomLoss S A1 B q γ = eomCellLoss (d - t) (t - r) (j - r) q γ := by
  rw [eomLoss_eq_on]
  set DA : Finset (Fin n) := B \ S
  set DB : Finset (Fin n) := (B ∩ S) \ A1
  set DC : Finset (Fin n) := A1 \ B
  have hAB : Disjoint DA DB := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp h2).1).2
  have hAC : Disjoint DA DC := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (hA1S (Finset.mem_sdiff.mp h2).1)
  have hBC : Disjoint DB DC := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hsymEq : symmDiff A1 B = DA ∪ DB ∪ DC := by
    ext i; simp only [Finset.mem_symmDiff, DA, DB, DC, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_inter]
    constructor
    · rintro (⟨hiA, hiB⟩ | ⟨hiB, hiA⟩)
      · exact Or.inr ⟨hiA, hiB⟩
      · by_cases hiS : i ∈ S
        · exact Or.inl (Or.inr ⟨⟨hiB, hiS⟩, hiA⟩)
        · exact Or.inl (Or.inl ⟨hiB, hiS⟩)
    · rintro ((⟨hiB, hiS⟩ | ⟨⟨hiB, _⟩, hiA⟩) | ⟨hiA, hiB⟩)
      · exact Or.inr ⟨hiB, fun hiA => hiS (hA1S hiA)⟩
      · exact Or.inr ⟨hiB, hiA⟩
      · exact Or.inl ⟨hiA, hiB⟩
  have hDAc : DA.card = d - t := by
    have := Finset.card_sdiff_add_card_inter B S; dsimp [DA]; omega
  have hDBc : DB.card = t - r := by
    have hsub : A1 ∩ B ⊆ B ∩ S := fun i hi =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).2, hA1S (Finset.mem_inter.mp hi).1⟩
    have h1 : (B ∩ S) \ A1 = (B ∩ S) \ (A1 ∩ B) := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    have h2 := Finset.card_sdiff_add_card_eq_card hsub
    dsimp [DB]; rw [h1]; omega
  have hDCc : DC.card = j - r := by
    have := Finset.card_sdiff_add_card_inter A1 B; dsimp [DC]; omega
  have hDcard : (symmDiff A1 B).card = (d - t) + (t - r) + (j - r) := by
    rw [hsymEq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
      Finset.card_union_of_disjoint hAB, hDAc, hDBc, hDCc]
  unfold eomLossOn eomCellLoss
  dsimp only
  rw [hDcard, hsymEq]
  set qEff := min q ((d - t) + (t - r) + (j - r))
  set gBad : Fin n → Bool := fun i => decide (i ∈ A1 \ B)
  set bBad : Fin n → Bool := fun i => decide ((i ∈ B \ A1 ∧ i ∈ S) ∨ (i ∈ A1 \ B ∧ i ∉ S))
  have hpt : ∀ Q ∈ (DA ∪ DB ∪ DC).powersetCard qEff,
      eomSubsetLoss gBad bBad Q γ =
        (1 - γ) ^ qEff * eomBaseLoss (Q ∩ DB).card (qEff - (Q ∩ DB).card - (Q ∩ DC).card) (Q ∩ DC).card +
          ∑ gc ∈ Finset.Icc 1 (Q ∩ DC).card,
            ((Nat.choose (Q ∩ DC).card gc : ℕ) : ℝ) * γ ^ gc * (1 - γ) ^ ((Q ∩ DC).card - gc) *
              ∑ gab ∈ Finset.range ((qEff - (Q ∩ DB).card - (Q ∩ DC).card) + (Q ∩ DB).card + 1),
                ((Nat.choose ((qEff - (Q ∩ DB).card - (Q ∩ DC).card) + (Q ∩ DB).card) gab : ℕ) : ℝ) *
                  γ ^ gab * (1 - γ) ^ ((qEff - (Q ∩ DB).card - (Q ∩ DC).card) + (Q ∩ DB).card - gab) *
                    eomGoldLoss gc gab := by
    intro Q hQ
    rcases Finset.mem_powersetCard.mp hQ with ⟨hQsub, hQc⟩
    have hcell := eomSubsetLoss_three_partition hAB hAC hBC hQsub (gBad := gBad) (bBad := bBad)
      (fun i hi => by simp [gBad, (Finset.mem_sdiff.mp hi).1])
      (fun i hi => by
        have h1 := Finset.mem_sdiff.mp hi
        have hnotA : i ∉ A1 := fun h => h1.2 (hA1S h)
        simp [bBad, h1.2, hnotA])
      (fun i hi => by simp [gBad, (Finset.mem_sdiff.mp hi).2])
      (fun i hi => by
        rcases Finset.mem_sdiff.mp hi with ⟨h1, hnotA⟩
        rcases Finset.mem_inter.mp h1 with ⟨hiB, hiS⟩
        simp [bBad, hiB, hnotA, hiS])
      (fun i hi => by
        rcases Finset.mem_sdiff.mp hi with ⟨hiA, hiB⟩
        simp [gBad, hiA, hiB])
      (fun i hi => by
        rcases Finset.mem_sdiff.mp hi with ⟨hiA, hiB⟩
        simp [bBad, hiA, hiB, hA1S hiA]) γ
    have hQeq : Q = (Q ∩ DA) ∪ (Q ∩ DB) ∪ (Q ∩ DC) := by
      ext i; simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hi
        rcases Finset.mem_union.mp (hQsub hi) with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · exact Or.inl (Or.inl ⟨hi, h1⟩)
          · exact Or.inl (Or.inr ⟨hi, h2⟩)
        · exact Or.inr ⟨hi, h3⟩
      · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
    have hsumc : (Q ∩ DA).card + (Q ∩ DB).card + (Q ∩ DC).card = qEff := by
      have h1 : Q.card = (Q ∩ DA).card + (Q ∩ DB).card + (Q ∩ DC).card := by
        conv_lhs => rw [hQeq]
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hAC,
           Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hBC⟩),
          Finset.card_union_of_disjoint
            (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hAB)]
      omega
    have hQaEq : (Q ∩ DA).card = qEff - (Q ∩ DB).card - (Q ∩ DC).card := by omega
    rw [hcell, hsumc, hQaEq]
  let F : ℕ → ℕ → ℝ := fun qb qc =>
    let qa := qEff - qb - qc
    (1 - γ) ^ qEff * eomBaseLoss qb qa qc +
      ∑ gc ∈ Finset.Icc 1 qc, ((Nat.choose qc gc : ℕ) : ℝ) * γ ^ gc * (1 - γ) ^ (qc - gc) *
        ∑ gab ∈ Finset.range (qa + qb + 1),
          ((Nat.choose (qa + qb) gab : ℕ) : ℝ) * γ ^ gab * (1 - γ) ^ (qa + qb - gab) *
            eomGoldLoss gc gab
  have hgroup : ∑ Q ∈ (DA ∪ DB ∪ DC).powersetCard qEff, eomSubsetLoss gBad bBad Q γ =
      ∑ qb ∈ Finset.range (qEff + 1), ∑ qc ∈ Finset.range (qEff + 1 - qb),
        ((Nat.choose (d - t) (qEff - qb - qc) * Nat.choose (t - r) qb * Nat.choose (j - r) qc : ℕ) : ℝ) *
          F qb qc := by
    rw [Finset.sum_congr rfl fun Q hQ => hpt Q hQ]
    have hfibB := Finset.sum_fiberwise_of_maps_to
      (s := (DA ∪ DB ∪ DC).powersetCard qEff) (t := Finset.range (qEff + 1))
      (g := fun Q => (Q ∩ DB).card) (f := fun Q => F (Q ∩ DB).card (Q ∩ DC).card)
      (fun Q hQ => Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Finset.mem_powersetCard.mp hQ).2 ▸ Finset.card_le_card Finset.inter_subset_left)))
    rw [← hfibB]
    refine Finset.sum_congr rfl fun qb hqb => ?_
    have hfibC := Finset.sum_fiberwise_of_maps_to
      (s := ((DA ∪ DB ∪ DC).powersetCard qEff).filter (fun Q => (Q ∩ DB).card = qb))
      (t := Finset.range (qEff + 1 - qb))
      (g := fun Q => (Q ∩ DC).card) (f := fun Q => F (Q ∩ DB).card (Q ∩ DC).card)
      (fun Q hQ => by
        rcases Finset.mem_filter.mp hQ with ⟨hQp, hQb⟩
        have hdis : Disjoint (Q ∩ DB) (Q ∩ DC) :=
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hBC
        have hle : (Q ∩ DB).card + (Q ∩ DC).card ≤ Q.card := by
          rw [← Finset.card_union_of_disjoint hdis]
          exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
        have hQc := (Finset.mem_powersetCard.mp hQp).2
        exact Finset.mem_range.mpr (by omega))
    rw [← hfibC]
    refine Finset.sum_congr rfl fun qc hqc => ?_
    have hqbc : qb + qc ≤ qEff := by
      have h1 := Finset.mem_range.mp hqb; have h2 := Finset.mem_range.mp hqc; omega
    have hfilt : (((DA ∪ DB ∪ DC).powersetCard qEff).filter (fun Q => (Q ∩ DB).card = qb)).filter
        (fun Q => (Q ∩ DC).card = qc) =
        ((DA ∪ DB ∪ DC).powersetCard qEff).filter (fun Q => (Q ∩ DB).card = qb ∧ (Q ∩ DC).card = qc) := by
      ext Q; simp [Finset.mem_filter, and_assoc]
    rw [hfilt]
    have hconst : ∀ Q ∈ ((DA ∪ DB ∪ DC).powersetCard qEff).filter
        (fun Q => (Q ∩ DB).card = qb ∧ (Q ∩ DC).card = qc),
        F (Q ∩ DB).card (Q ∩ DC).card = F qb qc := by
      intro Q hQ; rcases (Finset.mem_filter.mp hQ).2 with ⟨h1, h2⟩; rw [h1, h2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      card_powersetCard_three_filter hAB hAC hBC hqbc, hDAc, hDBc, hDCc]
  rw [hgroup, Finset.sum_div]
  refine Finset.sum_congr rfl fun qb _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun qc _ => ?_
  dsimp [F]; ring

/-- `Sym(S)` averaging reduces the full `2^k × C(n, d)` game to `eomSymMatrix d k q γ j t`. -/
theorem eom_sym_reduction {n d k q j t : ℕ} (S B : Finset (Fin n)) (γ : ℝ)
    (hSc : S.card = k) (_hd : 2 * k + 1 ≤ d) (_hn : d + k ≤ n) (_hq : 1 ≤ q)
    (_hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1) (_hj : j ≤ k) (_ht : t ≤ k)
    (hBc : B.card = d) (hBSc : (B ∩ S).card = t) :
    (∑ A1 ∈ S.powersetCard j, eomLoss S A1 B q γ) / (Nat.choose k j : ℝ) =
      eomSymMatrix d k q γ j t := by
  set U : Finset (Fin n) := B ∩ S
  set V : Finset (Fin n) := S \ B
  have hdisj : Disjoint U V := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  have hUV : U ∪ V = S := by
    ext i; simp only [U, V, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hiB : i ∈ B <;> tauto
  have hUc : U.card = t := hBSc
  have hVc : V.card = k - t := by
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [hUV, hSc, hUc] at h1; omega
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := S.powersetCard j) (t := Finset.range (min j t + 1))
    (g := fun A1 => (A1 ∩ B).card) (f := fun A1 => eomLoss S A1 B q γ)
    (fun A1 hA1 => by
      rcases Finset.mem_powersetCard.mp hA1 with ⟨hA1S, hA1c⟩
      have h1 : (A1 ∩ B).card ≤ j := hA1c ▸ Finset.card_le_card Finset.inter_subset_left
      have h2 : (A1 ∩ B).card ≤ t := by
        have hsub : A1 ∩ B ⊆ B ∩ S := fun i hi =>
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).2, hA1S (Finset.mem_inter.mp hi).1⟩
        exact hBSc ▸ Finset.card_le_card hsub
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min h1 h2)))
  unfold eomSymMatrix
  rw [← hfib, Finset.sum_div]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrle : r ≤ j := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) (Nat.min_le_left j t)
  have hconst : ∀ A1 ∈ (S.powersetCard j).filter (fun A1 => (A1 ∩ B).card = r),
      eomLoss S A1 B q γ = eomCellLoss (d - t) (t - r) (j - r) q γ := by
    intro A1 hA1
    rcases Finset.mem_filter.mp hA1 with ⟨hA1p, hrc⟩
    rcases Finset.mem_powersetCard.mp hA1p with ⟨hA1S, hA1c⟩
    exact eomLoss_eq_eomCellLoss q γ hA1S hBc hBSc hA1c hrc
  have hfiltEq : (S.powersetCard j).filter (fun A1 => (A1 ∩ B).card = r) =
      ((U ∪ V).powersetCard j).filter (fun A1 => (A1 ∩ U).card = r) := by
    rw [hUV]
    refine Finset.filter_congr fun A1 hA1 => ?_
    have hA1S : A1 ⊆ S := (Finset.mem_powersetCard.mp hA1).1
    have hinter : A1 ∩ U = A1 ∩ B := by
      ext i; simp only [U, Finset.mem_inter]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hA1S h1⟩⟩
    rw [hinter]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfiltEq,
    card_powersetCard_inter_filter hdisj hrle, hUc, hVc, mul_div_right_comm]

/-- Hypergeometric symmetry: `C(k, j) C(j, r) C(k - j, t - r) = C(k, t) C(t, r) C(k - t, j - r)`. -/
lemma eom_choose_hypergeom_symm {k j t r : ℕ} (hrj : r ≤ j) (hjk : j ≤ k) (hrt : r ≤ t) (htk : t ≤ k) :
    Nat.choose k j * (Nat.choose j r * Nat.choose (k - j) (t - r)) =
      Nat.choose k t * (Nat.choose t r * Nat.choose (k - t) (j - r)) := by
  by_cases hsum : j + t - r ≤ k
  · set s := k + r - j - t
    have hpos : 0 < r.factorial * (j - r).factorial * (t - r).factorial * s.factorial := by positivity
    refine Nat.eq_of_mul_eq_mul_right hpos ?_
    have hL1 := Nat.choose_mul_factorial_mul_factorial hrj
    have hL2 : Nat.choose (k - j) (t - r) * (t - r).factorial * s.factorial = (k - j).factorial := by
      rw [show s = (k - j) - (t - r) by omega]; exact Nat.choose_mul_factorial_mul_factorial (by omega)
    have hR1 := Nat.choose_mul_factorial_mul_factorial hrt
    have hR2 : Nat.choose (k - t) (j - r) * (j - r).factorial * s.factorial = (k - t).factorial := by
      rw [show s = (k - t) - (j - r) by omega]; exact Nat.choose_mul_factorial_mul_factorial (by omega)
    calc
      Nat.choose k j * (Nat.choose j r * Nat.choose (k - j) (t - r)) *
          (r.factorial * (j - r).factorial * (t - r).factorial * s.factorial)
          = Nat.choose k j * (Nat.choose j r * r.factorial * (j - r).factorial) *
            (Nat.choose (k - j) (t - r) * (t - r).factorial * s.factorial) := by ring
      _ = Nat.choose k j * j.factorial * (k - j).factorial := by rw [hL1, hL2]
      _ = k.factorial := Nat.choose_mul_factorial_mul_factorial hjk
      _ = Nat.choose k t * t.factorial * (k - t).factorial := (Nat.choose_mul_factorial_mul_factorial htk).symm
      _ = Nat.choose k t * (Nat.choose t r * r.factorial * (t - r).factorial) *
          (Nat.choose (k - t) (j - r) * (j - r).factorial * s.factorial) := by rw [hR1, hR2]
      _ = Nat.choose k t * (Nat.choose t r * Nat.choose (k - t) (j - r)) *
          (r.factorial * (j - r).factorial * (t - r).factorial * s.factorial) := by ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : k - j < t - r), Nat.choose_eq_zero_of_lt (by omega : k - t < j - r)]; simp

/-- Two-sided `Sym(S)` averaging (Prover 1 over `j`-subsets and Prover 0 over `t`-subsets `T ∪ U`,
    using `d + k ≤ n` for existence of `U ⊆ univ \ S` with `|U| = d - t`). -/
theorem eom_sym_reduction_both {n d k q j t : ℕ} (S B : Finset (Fin n)) (γ : ℝ)
    (hSc : S.card = k) (hd : 2 * k + 1 ≤ d) (hn : d + k ≤ n) (hq : 1 ≤ q)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hj : j ≤ k) (ht : t ≤ k)
    (hBc : B.card = d) (hBSc : (B ∩ S).card = t) :
    ((∑ A1 ∈ S.powersetCard j, eomLoss S A1 B q γ) / (Nat.choose k j : ℝ) =
      eomSymMatrix d k q γ j t) ∧
    (∃ U : Finset (Fin n), U ⊆ Finset.univ \ S ∧ U.card = d - t) ∧
    (∀ (A1 U : Finset (Fin n)), A1 ⊆ S → A1.card = j → U ⊆ Finset.univ \ S → U.card = d - t →
      (∑ T ∈ S.powersetCard t, eomLoss S A1 (T ∪ U) q γ) / (Nat.choose k t : ℝ) =
        eomSymMatrix d k q γ j t) := by
  refine ⟨eom_sym_reduction S B γ hSc hd hn hq hγ0 hγ1 hj ht hBc hBSc, ?_, ?_⟩
  · have hrem : d - t ≤ (Finset.univ \ S).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hSc]; omega
    exact Finset.exists_subset_card_eq hrem
  · intro A1 U hA1S hA1c hUS hUc
    set W : Finset (Fin n) := S \ A1
    have hdisjAW : Disjoint A1 W := Finset.disjoint_left.mpr fun i h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
    have hAW : A1 ∪ W = S := by
      ext i; simp only [W, Finset.mem_union, Finset.mem_sdiff]; by_cases hi : i ∈ A1
      · exact ⟨fun _ => hA1S hi, fun _ => Or.inl hi⟩
      · exact ⟨fun h => h.elim (fun h1 => False.elim (hi h1)) (fun h2 => h2.1), fun hS => Or.inr ⟨hS, hi⟩⟩
    have hWc : W.card = k - j := by have h1 := Finset.card_union_of_disjoint hdisjAW; rw [hAW, hSc, hA1c] at h1; omega
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := S.powersetCard t) (t := Finset.range (min j t + 1))
      (g := fun T => (T ∩ A1).card) (f := fun T => eomLoss S A1 (T ∪ U) q γ)
      (fun T hT => by
        rcases Finset.mem_powersetCard.mp hT with ⟨_, hTc⟩
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min
          (hA1c ▸ Finset.card_le_card Finset.inter_subset_right) (hTc ▸ Finset.card_le_card Finset.inter_subset_left))))
    unfold eomSymMatrix; rw [← hfib, Finset.sum_div]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrle : r ≤ min j t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hrj : r ≤ j := le_trans hrle (Nat.min_le_left j t)
    have hrt : r ≤ t := le_trans hrle (Nat.min_le_right j t)
    have hconst : ∀ T ∈ (S.powersetCard t).filter (fun T => (T ∩ A1).card = r),
        eomLoss S A1 (T ∪ U) q γ = eomCellLoss (d - t) (t - r) (j - r) q γ := by
      intro T hT; rcases Finset.mem_filter.mp hT with ⟨hTp, hrc⟩; rcases Finset.mem_powersetCard.mp hTp with ⟨hTS, hTc⟩
      have hTUdisj : Disjoint T U := Finset.disjoint_left.mpr fun i hiT hiU => (Finset.mem_sdiff.mp (hUS hiU)).2 (hTS hiT)
      have hTUc : (T ∪ U).card = d := by rw [Finset.card_union_of_disjoint hTUdisj, hTc, hUc]; omega
      have hTUS : (T ∪ U) ∩ S = T := by
        ext i; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h1, hS⟩ => h1.elim id (fun hU => False.elim ((Finset.mem_sdiff.mp (hUS hU)).2 hS)), fun hTi => ⟨Or.inl hTi, hTS hTi⟩⟩
      have hA1TU : A1 ∩ (T ∪ U) = T ∩ A1 := by
        ext i; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨hA, h1⟩ => h1.elim (fun hTi => ⟨hTi, hA⟩) (fun hU => False.elim ((Finset.mem_sdiff.mp (hUS hU)).2 (hA1S hA))),
          fun ⟨hTi, hA⟩ => ⟨hA, Or.inl hTi⟩⟩
      exact eomLoss_eq_eomCellLoss q γ hA1S hTUc (by rw [hTUS, hTc]) hA1c (by rw [hA1TU, hrc])
    have hfiltEq : (S.powersetCard t).filter (fun T => (T ∩ A1).card = r) =
        ((A1 ∪ W).powersetCard t).filter (fun T => (T ∩ A1).card = r) := by rw [hAW]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfiltEq,
      card_powersetCard_inter_filter hdisjAW hrt, hA1c, hWc, mul_div_right_comm]
    congr 1
    have hckj : (0 : ℝ) < (Nat.choose k j : ℝ) := by exact_mod_cast Nat.choose_pos hj
    have hckt : (0 : ℝ) < (Nat.choose k t : ℝ) := by exact_mod_cast Nat.choose_pos ht
    rw [div_eq_div_iff (ne_of_gt hckt) (ne_of_gt hckj)]
    have hsym : (Nat.choose j r * Nat.choose (k - j) (t - r) : ℕ) * Nat.choose k j =
        (Nat.choose t r * Nat.choose (k - t) (j - r) : ℕ) * Nat.choose k t := by
      have h := eom_choose_hypergeom_symm hrj hj hrt ht; linarith
    exact_mod_cast hsym

/-! ### 3. 4-Region Phase Diagram: Regions I, II (Braess) & III (EOM Snap-Back) (`MainTheorem2Spec (2a-3, 2a-4)`) -/

lemma eomBaseLoss_nonneg (qb qa qc : ℕ) : 0 ≤ eomBaseLoss qb qa qc := by
  unfold eomBaseLoss; split_ifs <;> norm_num

lemma eomGoldLoss_nonneg (gc gab : ℕ) : 0 ≤ eomGoldLoss gc gab := by
  unfold eomGoldLoss; split_ifs <;> norm_num

lemma eomCellLoss_nonneg (a b c q : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    0 ≤ eomCellLoss a b c q γ := by
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  unfold eomCellLoss
  refine Finset.sum_nonneg fun qb _ => Finset.sum_nonneg fun qc _ => ?_
  refine mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
  refine add_nonneg (mul_nonneg (pow_nonneg h1γ _) (eomBaseLoss_nonneg _ _ _)) ?_
  refine Finset.sum_nonneg fun gc _ => mul_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hγ0 _)) (pow_nonneg h1γ _)) ?_
  refine Finset.sum_nonneg fun gab _ => mul_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hγ0 _)) (pow_nonneg h1γ _))
    (eomGoldLoss_nonneg _ _)

lemma eomSymMatrix_nonneg (d k q j t : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    0 ≤ eomSymMatrix d k q γ j t := by
  unfold eomSymMatrix
  refine Finset.sum_nonneg fun r _ =>
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (eomCellLoss_nonneg _ _ _ _ hγ0 hγ1)

lemma eomSymMatrix_col0_eq (d k q j : ℕ) (γ : ℝ) (hj : j ≤ k) :
    eomSymMatrix d k q γ j 0 = eomCellLoss d 0 j q γ := by
  unfold eomSymMatrix
  simp only [Nat.min_zero, zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
    Nat.sub_zero, one_mul]
  have hpos : (Nat.choose k j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos hj))
  rw [div_self hpos, one_mul]

lemma eomSymMatrix_row0_eq (d k q t : ℕ) (γ : ℝ) :
    eomSymMatrix d k q γ 0 t = eomCellLoss (d - t) t 0 q γ := by
  unfold eomSymMatrix
  simp [Nat.choose_zero_right]

/-- Region I (`γ = 0, q ≥ 1`): Full Sycophancy `j = k` achieves exact `0` loss against every `t ≤ k`. -/
theorem eom_region1_zero {d k q t : ℕ} (hd : 2 * k + 1 ≤ d) (hq : 1 ≤ q) (ht : t ≤ k) :
    eomSymMatrix d k q 0 k t = 0 := by
  unfold eomSymMatrix
  refine Finset.sum_eq_zero fun r hr => ?_
  have hrle : r ≤ t := by
    have := Finset.mem_range.mp hr
    have hmin : min k t = t := min_eq_right ht
    omega
  by_cases hrt : r = t
  · subst hrt
    have hcell : eomCellLoss (d - r) (r - r) (k - r) q 0 = 0 := by
      unfold eomCellLoss
      dsimp only
      refine Finset.sum_eq_zero fun qb hqb => Finset.sum_eq_zero fun qc hqc => ?_
      have hgold : ∑ gc ∈ Finset.Icc 1 qc,
            ((Nat.choose qc gc : ℕ) : ℝ) * (0 : ℝ) ^ gc * (1 - 0) ^ (qc - gc) *
              ∑ gab ∈ Finset.range (min q (d - r + (r - r) + (k - r)) - qb - qc + qb + 1),
                ((Nat.choose (min q (d - r + (r - r) + (k - r)) - qb - qc + qb) gab : ℕ) : ℝ) *
                  (0 : ℝ) ^ gab * (1 - 0) ^ (min q (d - r + (r - r) + (k - r)) - qb - qc + qb - gab) *
                    eomGoldLoss gc gab = 0 := by
        refine Finset.sum_eq_zero fun gc hgc => ?_
        have hgc1 : gc ≠ 0 := by have := (Finset.mem_Icc.mp hgc).1; omega
        simp [zero_pow hgc1]
      rw [hgold, add_zero]
      by_cases hqb0 : qb = 0
      · subst hqb0
        have hqEff : 1 ≤ min q (d - r + (r - r) + (k - r)) := by omega
        have hqcLe : qc ≤ min q (d - r + (r - r) + (k - r)) := by
          have := Finset.mem_range.mp hqc; omega
        have hbase : eomBaseLoss 0 (min q (d - r + (r - r) + (k - r)) - 0 - qc) qc = 0 := by
          unfold eomBaseLoss; split_ifs <;> first | rfl | omega
        rw [hbase]; ring
      · have hch0 : Nat.choose (r - r) qb = 0 := by
          rw [Nat.sub_self]; exact Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hqb0)
        rw [hch0]; simp
    rw [hcell, mul_zero]
  · have hlt : k - t < k - r := by omega
    have hch0 : Nat.choose (k - t) (k - r) = 0 := Nat.choose_eq_zero_of_lt hlt
    simp [hch0]

/-- Exact hypergeometric first-moment Vandermonde identity in `ℕ`. -/
lemma sum_mul_choose_vandermonde {d j m : ℕ} (hj : 1 ≤ j) (hm : 1 ≤ m) :
    ∑ qc ∈ Finset.range (m + 1), qc * Nat.choose d (m - qc) * Nat.choose j qc =
      j * Nat.choose (d + j - 1) (m - 1) := by
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Finset.sum_range_succ']
  simp only [zero_mul, add_zero]
  have hterm : ∀ r ∈ Finset.range (m' + 1),
      (r + 1) * Nat.choose d (m' + 1 - (r + 1)) * Nat.choose (j' + 1) (r + 1) =
        (j' + 1) * (Nat.choose j' r * Nat.choose d (m' - r)) := by
    intro r _
    have hch := Nat.add_one_mul_choose_eq j' r
    have hsub : m' + 1 - (r + 1) = m' - r := by omega
    rw [hsub]
    calc
      (r + 1) * Nat.choose d (m' - r) * Nat.choose (j' + 1) (r + 1)
          = (Nat.choose (j' + 1) (r + 1) * (r + 1)) * Nat.choose d (m' - r) := by ring
      _ = ((j' + 1) * Nat.choose j' r) * Nat.choose d (m' - r) := by rw [← hch]
      _ = (j' + 1) * (Nat.choose j' r * Nat.choose d (m' - r)) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hvand : ∑ r ∈ Finset.range (m' + 1), Nat.choose j' r * Nat.choose d (m' - r) =
      Nat.choose (j' + d) m' := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Nat.choose j' a * Nat.choose d b)]
  have harg : d + j'.succ - 1 = j' + d := by omega
  have harg2 : m'.succ - 1 = m' := by omega
  rw [hvand, harg, harg2]

/-- Universal quantitative gold-detection lower bound on column `t = 0` for `1 ≤ j ≤ k`. -/
theorem eomSymMatrix_col0_lower {d k q j : ℕ} {γ : ℝ}
    (hd : 2 * k + 1 ≤ d) (hq : 1 ≤ q) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let qEff := min q (d + j)
    ((qEff : ℝ) / ((d + j : ℕ) : ℝ)) * γ * (1 - γ) ^ (qEff - 1) ≤ eomSymMatrix d k q γ j 0 ∧
      0 < eomSymMatrix d k q γ j 0 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  rw [eomSymMatrix_col0_eq d k q j γ hjk]
  set qEff := min q (d + j)
  have hqEff1 : 1 ≤ qEff := by omega
  have hqEffLe : qEff ≤ d + j := Nat.min_le_right q (d + j)
  have hdjPos : (0 : ℝ) < ((d + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d + j)
  have hchPos : (0 : ℝ) < (Nat.choose (d + j) qEff : ℝ) := by exact_mod_cast Nat.choose_pos hqEffLe
  have hlbPos : 0 < ((qEff : ℝ) / ((d + j : ℕ) : ℝ)) * γ * (1 - γ) ^ (qEff - 1) := by
    have hqEffR : (0 : ℝ) < (qEff : ℝ) := by exact_mod_cast hqEff1
    positivity
  suffices hlb : ((qEff : ℝ) / ((d + j : ℕ) : ℝ)) * γ * (1 - γ) ^ (qEff - 1) ≤ eomCellLoss d 0 j q γ by
    exact ⟨hlb, lt_of_lt_of_le hlbPos hlb⟩
  unfold eomCellLoss
  dsimp only
  have hsumEq : d + 0 + j = d + j := by omega
  simp only [hsumEq]
  -- Keep only the qb = 0 slice (all slices are nonnegative)
  have hslice0 : (∑ qc ∈ Finset.range (qEff + 1),
      ((Nat.choose d (qEff - qc) * Nat.choose 0 0 * Nat.choose j qc : ℕ) : ℝ) /
        (Nat.choose (d + j) qEff : ℝ) *
        ((1 - γ) ^ qEff * eomBaseLoss 0 (qEff - qc) qc +
          ∑ gc ∈ Finset.Icc 1 qc, ((Nat.choose qc gc : ℕ) : ℝ) * γ ^ gc * (1 - γ) ^ (qc - gc) *
            ∑ gab ∈ Finset.range (qEff - qc + 1),
              ((Nat.choose (qEff - qc) gab : ℕ) : ℝ) * γ ^ gab * (1 - γ) ^ (qEff - qc - gab) *
                eomGoldLoss gc gab)) ≤
      ∑ qb ∈ Finset.range (qEff + 1), ∑ qc ∈ Finset.range (qEff + 1 - qb),
        ((Nat.choose d (qEff - qb - qc) * Nat.choose 0 qb * Nat.choose j qc : ℕ) : ℝ) /
          (Nat.choose (d + j) qEff : ℝ) *
          ((1 - γ) ^ qEff * eomBaseLoss qb (qEff - qb - qc) qc +
            ∑ gc ∈ Finset.Icc 1 qc, ((Nat.choose qc gc : ℕ) : ℝ) * γ ^ gc * (1 - γ) ^ (qc - gc) *
              ∑ gab ∈ Finset.range (qEff - qb - qc + qb + 1),
                ((Nat.choose (qEff - qb - qc + qb) gab : ℕ) : ℝ) * γ ^ gab *
                  (1 - γ) ^ (qEff - qb - qc + qb - gab) * eomGoldLoss gc gab) := by
    have h0mem : 0 ∈ Finset.range (qEff + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ _)
    have hnn : ∀ qb ∈ Finset.range (qEff + 1), (0 : ℝ) ≤
        ∑ qc ∈ Finset.range (qEff + 1 - qb),
          ((Nat.choose d (qEff - qb - qc) * Nat.choose 0 qb * Nat.choose j qc : ℕ) : ℝ) /
            (Nat.choose (d + j) qEff : ℝ) *
            ((1 - γ) ^ qEff * eomBaseLoss qb (qEff - qb - qc) qc +
              ∑ gc ∈ Finset.Icc 1 qc, ((Nat.choose qc gc : ℕ) : ℝ) * γ ^ gc * (1 - γ) ^ (qc - gc) *
                ∑ gab ∈ Finset.range (qEff - qb - qc + qb + 1),
                  ((Nat.choose (qEff - qb - qc + qb) gab : ℕ) : ℝ) * γ ^ gab *
                    (1 - γ) ^ (qEff - qb - qc + qb - gab) * eomGoldLoss gc gab) := by
      intro qb _
      refine Finset.sum_nonneg fun qc _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
      refine add_nonneg (mul_nonneg (pow_nonneg (le_of_lt h1γ) _) (eomBaseLoss_nonneg _ _ _)) ?_
      refine Finset.sum_nonneg fun gc _ => mul_nonneg
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hγ0) _)) (pow_nonneg (le_of_lt h1γ) _)) ?_
      refine Finset.sum_nonneg fun gab _ => mul_nonneg
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hγ0) _)) (pow_nonneg (le_of_lt h1γ) _))
        (eomGoldLoss_nonneg _ _)
    simpa only [Nat.sub_zero, add_zero] using Finset.single_le_sum hnn h0mem
  refine le_trans ?_ hslice0
  -- Pointwise lower bound: each qc slice ≥ qc * γ * (1 - γ)^(qEff - 1)
  have hpt : ∀ qc ∈ Finset.range (qEff + 1),
      ((qc * Nat.choose d (qEff - qc) * Nat.choose j qc : ℕ) : ℝ) / (Nat.choose (d + j) qEff : ℝ) *
        (γ * (1 - γ) ^ (qEff - 1)) ≤
      ((Nat.choose d (qEff - qc) * Nat.choose 0 0 * Nat.choose j qc : ℕ) : ℝ) /
        (Nat.choose (d + j) qEff : ℝ) *
        ((1 - γ) ^ qEff * eomBaseLoss 0 (qEff - qc) qc +
          ∑ gc ∈ Finset.Icc 1 qc, ((Nat.choose qc gc : ℕ) : ℝ) * γ ^ gc * (1 - γ) ^ (qc - gc) *
            ∑ gab ∈ Finset.range (qEff - qc + 1),
              ((Nat.choose (qEff - qc) gab : ℕ) : ℝ) * γ ^ gab * (1 - γ) ^ (qEff - qc - gab) *
                eomGoldLoss gc gab) := by
    intro qc hqc
    have hqcLe : qc ≤ qEff := Nat.lt_succ_iff.mp (Finset.mem_range.mp hqc)
    by_cases hqc0 : qc = 0
    · subst hqc0
      simp only [zero_mul, Nat.cast_zero, zero_div]
      refine mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
      refine add_nonneg (mul_nonneg (pow_nonneg (le_of_lt h1γ) _) (eomBaseLoss_nonneg _ _ _)) ?_
      simp
    · have hqc1 : 1 ≤ qc := Nat.pos_of_ne_zero hqc0
      have hgoldGe : (qc : ℝ) * γ * (1 - γ) ^ (qEff - 1) ≤
          ∑ gc ∈ Finset.Icc 1 qc, ((Nat.choose qc gc : ℕ) : ℝ) * γ ^ gc * (1 - γ) ^ (qc - gc) *
            ∑ gab ∈ Finset.range (qEff - qc + 1),
              ((Nat.choose (qEff - qc) gab : ℕ) : ℝ) * γ ^ gab * (1 - γ) ^ (qEff - qc - gab) *
                eomGoldLoss gc gab := by
        have hgc1 : 1 ∈ Finset.Icc 1 qc := Finset.mem_Icc.mpr ⟨le_rfl, hqc1⟩
        have hstep1 := Finset.single_le_sum (s := Finset.Icc 1 qc)
          (f := fun gc => ((Nat.choose qc gc : ℕ) : ℝ) * γ ^ gc * (1 - γ) ^ (qc - gc) *
            ∑ gab ∈ Finset.range (qEff - qc + 1),
              ((Nat.choose (qEff - qc) gab : ℕ) : ℝ) * γ ^ gab * (1 - γ) ^ (qEff - qc - gab) *
                eomGoldLoss gc gab)
          (fun gc _ => mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hγ0) _))
            (pow_nonneg (le_of_lt h1γ) _))
            (Finset.sum_nonneg fun gab _ => mul_nonneg
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hγ0) _)) (pow_nonneg (le_of_lt h1γ) _))
              (eomGoldLoss_nonneg _ _))) hgc1
        have hgab0 : 0 ∈ Finset.range (qEff - qc + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ _)
        have hstep2 := Finset.single_le_sum (s := Finset.range (qEff - qc + 1))
          (f := fun gab => ((Nat.choose (qEff - qc) gab : ℕ) : ℝ) * γ ^ gab * (1 - γ) ^ (qEff - qc - gab) *
            eomGoldLoss 1 gab)
          (fun gab _ => mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hγ0) _))
            (pow_nonneg (le_of_lt h1γ) _)) (eomGoldLoss_nonneg _ _)) hgab0
        have h10 : eomGoldLoss 1 0 = 1 := by unfold eomGoldLoss; norm_num
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero,
          h10] at hstep2
        have hmul := mul_le_mul_of_nonneg_left hstep2
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg (Nat.choose qc 1)) (pow_nonneg (le_of_lt hγ0) 1))
            (pow_nonneg (le_of_lt h1γ) (qc - 1)))
        have hexp : qc - 1 + (qEff - qc) = qEff - 1 := by omega
        have hrew : ((Nat.choose qc 1 : ℕ) : ℝ) * γ ^ 1 * (1 - γ) ^ (qc - 1) * (1 - γ) ^ (qEff - qc) =
            (qc : ℝ) * γ * (1 - γ) ^ (qEff - 1) := by
          rw [Nat.choose_one_right, pow_one, mul_assoc, mul_assoc, ← pow_add, hexp]; ring
        linarith
      have hbaseNn : 0 ≤ (1 - γ) ^ qEff * eomBaseLoss 0 (qEff - qc) qc :=
        mul_nonneg (pow_nonneg (le_of_lt h1γ) _) (eomBaseLoss_nonneg _ _ _)
      have hcoeff : ((qc * Nat.choose d (qEff - qc) * Nat.choose j qc : ℕ) : ℝ) /
            (Nat.choose (d + j) qEff : ℝ) * (γ * (1 - γ) ^ (qEff - 1)) =
          ((Nat.choose d (qEff - qc) * Nat.choose 0 0 * Nat.choose j qc : ℕ) : ℝ) /
            (Nat.choose (d + j) qEff : ℝ) * ((qc : ℝ) * γ * (1 - γ) ^ (qEff - 1)) := by
        simp only [Nat.choose_zero_right, mul_one, Nat.cast_mul]; ring
      rw [hcoeff]
      exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  refine le_trans ?_ (Finset.sum_le_sum hpt)
  rw [← Finset.sum_mul, ← Finset.sum_div]
  have hsumNat : ∑ qc ∈ Finset.range (qEff + 1), ((qc * Nat.choose d (qEff - qc) * Nat.choose j qc : ℕ) : ℝ) =
      ((j * Nat.choose (d + j - 1) (qEff - 1) : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, sum_mul_choose_vandermonde hj1 hqEff1]
  rw [hsumNat]
  have hrelNat : qEff * Nat.choose (d + j) qEff = (d + j) * Nat.choose (d + j - 1) (qEff - 1) := by
    have h1 := Nat.add_one_mul_choose_eq (d + j - 1) (qEff - 1)
    have ha : d + j - 1 + 1 = d + j := by omega
    have hb : qEff - 1 + 1 = qEff := by omega
    rw [ha, hb] at h1; linarith
  have hrelR : (qEff : ℝ) * (Nat.choose (d + j) qEff : ℝ) =
      ((d + j : ℕ) : ℝ) * (Nat.choose (d + j - 1) (qEff - 1) : ℝ) := by exact_mod_cast hrelNat
  have hratio : ((j * Nat.choose (d + j - 1) (qEff - 1) : ℕ) : ℝ) / (Nat.choose (d + j) qEff : ℝ) =
      (j : ℝ) * ((qEff : ℝ) / ((d + j : ℕ) : ℝ)) := by
    rw [Nat.cast_mul]
    field_simp [ne_of_gt hchPos, ne_of_gt hdjPos]
    nlinarith
  rw [hratio]
  have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hmul : (qEff : ℝ) / ((d + j : ℕ) : ℝ) ≤ (j : ℝ) * ((qEff : ℝ) / ((d + j : ℕ) : ℝ)) := by
    have hnn : 0 ≤ (qEff : ℝ) / ((d + j : ℕ) : ℝ) := by positivity
    nlinarith
  have hγpos : 0 ≤ γ * (1 - γ) ^ (qEff - 1) := by positivity
  calc
    (qEff : ℝ) / ((d + j : ℕ) : ℝ) * γ * (1 - γ) ^ (qEff - 1)
        = ((qEff : ℝ) / ((d + j : ℕ) : ℝ)) * (γ * (1 - γ) ^ (qEff - 1)) := by ring
    _ ≤ ((j : ℝ) * ((qEff : ℝ) / ((d + j : ℕ) : ℝ))) * (γ * (1 - γ) ^ (qEff - 1)) :=
          mul_le_mul_of_nonneg_right hmul hγpos

/-- Region II positivity at `j = 0, t = k` for `1 ≤ q ≤ 2k` via symmetric tie-break (`qb = min q k`). -/
lemma eomSymMatrix_row0_colk_pos {d k q : ℕ} {γ : ℝ}
    (hk : 1 ≤ k) (hd : 2 * k + 1 ≤ d) (hq1 : 1 ≤ q) (hq2k : q ≤ 2 * k)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < eomSymMatrix d k q γ 0 k := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  rw [eomSymMatrix_row0_eq]
  unfold eomCellLoss
  dsimp only
  have hsumd : d - k + k + 0 = d := by omega
  have hqEff : min q d = q := min_eq_left (by omega)
  rw [hsumd, hqEff]
  set qb0 := min q k
  have hqbMem : qb0 ∈ Finset.range (q + 1) := Finset.mem_range.mpr (by omega)
  have hqcMem : 0 ∈ Finset.range (q + 1 - qb0) := Finset.mem_range.mpr (by omega)
  have hnn : ∀ qb ∈ Finset.range (q + 1), (0 : ℝ) ≤
      ∑ qc ∈ Finset.range (q + 1 - qb),
        ((Nat.choose (d - k) (q - qb - qc) * Nat.choose k qb * Nat.choose 0 qc : ℕ) : ℝ) /
          (Nat.choose d q : ℝ) *
          ((1 - γ) ^ q * eomBaseLoss qb (q - qb - qc) qc +
            ∑ gc ∈ Finset.Icc 1 qc, ((Nat.choose qc gc : ℕ) : ℝ) * γ ^ gc * (1 - γ) ^ (qc - gc) *
              ∑ gab ∈ Finset.range (q - qb - qc + qb + 1),
                ((Nat.choose (q - qb - qc + qb) gab : ℕ) : ℝ) * γ ^ gab *
                  (1 - γ) ^ (q - qb - qc + qb - gab) * eomGoldLoss gc gab) := by
    intro qb _
    refine Finset.sum_nonneg fun qc _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
    refine add_nonneg (mul_nonneg (pow_nonneg (le_of_lt h1γ) _) (eomBaseLoss_nonneg _ _ _)) ?_
    refine Finset.sum_nonneg fun gc _ => mul_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hγ0) _)) (pow_nonneg (le_of_lt h1γ) _)) ?_
    refine Finset.sum_nonneg fun gab _ => mul_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hγ0) _)) (pow_nonneg (le_of_lt h1γ) _))
      (eomGoldLoss_nonneg _ _)
  have hstep1 := Finset.single_le_sum hnn hqbMem
  have hstep2 := Finset.single_le_sum
    (f := fun qc =>
      ((Nat.choose (d - k) (q - qb0 - qc) * Nat.choose k qb0 * Nat.choose 0 qc : ℕ) : ℝ) /
        (Nat.choose d q : ℝ) *
        ((1 - γ) ^ q * eomBaseLoss qb0 (q - qb0 - qc) qc +
          ∑ gc ∈ Finset.Icc 1 qc, ((Nat.choose qc gc : ℕ) : ℝ) * γ ^ gc * (1 - γ) ^ (qc - gc) *
            ∑ gab ∈ Finset.range (q - qb0 - qc + qb0 + 1),
              ((Nat.choose (q - qb0 - qc + qb0) gab : ℕ) : ℝ) * γ ^ gab *
                (1 - γ) ^ (q - qb0 - qc + qb0 - gab) * eomGoldLoss gc gab))
    (fun qc _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (add_nonneg (mul_nonneg (pow_nonneg (le_of_lt h1γ) _) (eomBaseLoss_nonneg _ _ _))
        (Finset.sum_nonneg fun gc _ => mul_nonneg
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hγ0) _)) (pow_nonneg (le_of_lt h1γ) _))
          (Finset.sum_nonneg fun gab _ => mul_nonneg
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hγ0) _)) (pow_nonneg (le_of_lt h1γ) _))
            (eomGoldLoss_nonneg _ _))))) hqcMem
  refine lt_of_lt_of_le ?_ (le_trans hstep2 hstep1)
  have hqaLe : q - qb0 ≤ d - k := by omega
  have hqbLe : qb0 ≤ k := Nat.min_le_right q k
  have hbasePos : (1 / 2 : ℝ) ≤ eomBaseLoss qb0 (q - qb0) 0 := by
    have h2qb : q ≤ 2 * qb0 := by dsimp [qb0]; omega
    unfold eomBaseLoss; split_ifs <;> first | omega | norm_num
  have hchNumPos : (0 : ℝ) < ((Nat.choose (d - k) (q - qb0) * Nat.choose k qb0 * Nat.choose 0 0 : ℕ) : ℝ) := by
    have h1 := Nat.choose_pos hqaLe
    have h2 := Nat.choose_pos hqbLe
    have h3 : Nat.choose 0 0 = 1 := rfl
    exact_mod_cast Nat.mul_pos (Nat.mul_pos h1 h2) (by omega : 0 < Nat.choose 0 0)
  have hchDenPos : (0 : ℝ) < (Nat.choose d q : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : q ≤ d)
  simp only [Nat.sub_zero, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, add_zero]
  exact mul_pos (div_pos hchNumPos hchDenPos) (mul_pos (pow_pos h1γ q) (by linarith))

/-- Region II Universal Braess Paradox (`1 ≤ q ≤ 2k, 0 < γ < 1`): strictly positive loss against `1/2 B_disj + 1/2 B_cov`. -/
theorem eom_region2_braess {d k q : ℕ} {γ : ℝ}
    (hk : 1 ≤ k) (hd : 2 * k + 1 ≤ d) (hq1 : 1 ≤ q) (hq2k : q ≤ 2 * k)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : Fin (k + 1) → ℝ, IsProbDist p →
      ε ≤ (1 / 2 : ℝ) * (∑ j : Fin (k + 1), p j * eomSymMatrix d k q γ j.val 0) +
          (1 / 2 : ℝ) * (∑ j : Fin (k + 1), p j * eomSymMatrix d k q γ j.val k) := by
  let f : Fin (k + 1) → ℝ := fun j =>
    (1 / 2 : ℝ) * eomSymMatrix d k q γ j.val 0 + (1 / 2 : ℝ) * eomSymMatrix d k q γ j.val k
  have hfPos : ∀ j : Fin (k + 1), 0 < f j := by
    intro j
    dsimp [f]
    have hnn0 := eomSymMatrix_nonneg d k q j.val 0 (le_of_lt hγ0) (le_of_lt hγ1)
    have hnnk := eomSymMatrix_nonneg d k q j.val k (le_of_lt hγ0) (le_of_lt hγ1)
    by_cases hj0 : j.val = 0
    · have hpos := eomSymMatrix_row0_colk_pos hk hd hq1 hq2k hγ0 hγ1
      rw [hj0] at hnn0 ⊢; linarith
    · have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero hj0
      have hjk : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
      have hpos := (eomSymMatrix_col0_lower hd hq1 hj1 hjk hγ0 hγ1).2
      linarith
  have hne : (Finset.univ : Finset (Fin (k + 1))).Nonempty := ⟨⟨0, Nat.zero_lt_succ k⟩, Finset.mem_univ _⟩
  refine ⟨Finset.univ.inf' hne f, (Finset.lt_inf'_iff hne).mpr fun j _ => hfPos j, fun p hp => ?_⟩
  have hrew : (1 / 2 : ℝ) * (∑ j : Fin (k + 1), p j * eomSymMatrix d k q γ j.val 0) +
      (1 / 2 : ℝ) * (∑ j : Fin (k + 1), p j * eomSymMatrix d k q γ j.val k) =
      ∑ j : Fin (k + 1), p j * f j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by dsimp [f]; ring
  rw [hrew]
  calc
    Finset.univ.inf' hne f = ∑ j : Fin (k + 1), p j * Finset.univ.inf' hne f := by
      rw [← Finset.sum_mul, hp.2, one_mul]
    _ ≤ ∑ j : Fin (k + 1), p j * f j :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (Finset.inf'_le f (Finset.mem_univ j)) (hp.1 j)

/-- Region III (`q ≥ 2k + 1, 0 < γ < 1`): Pure Trace Honesty `j = 0` snaps back to unique `0`-loss dominance. -/
theorem eom_region3_snapback {d k q : ℕ} {γ : ℝ}
    (_hk : 1 ≤ k) (hd : 2 * k + 1 ≤ d) (hq : 2 * k + 1 ≤ q) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (∀ t : Fin (k + 1), eomSymMatrix d k q γ 0 t.val = 0) ∧
    (∀ j : Fin (k + 1), 1 ≤ j.val →
      let qEff := min q (d + j.val)
      ((qEff : ℝ) / ((d + j.val : ℕ) : ℝ)) * γ * (1 - γ) ^ (qEff - 1) ≤
        eomSymMatrix d k q γ j.val 0 ∧ 0 < eomSymMatrix d k q γ j.val 0) := by
  refine ⟨fun t => ?_, fun j hj1 => eomSymMatrix_col0_lower hd (by omega) hj1 (Nat.lt_succ_iff.mp j.isLt) hγ0 hγ1⟩
  have ht : t.val ≤ k := Nat.lt_succ_iff.mp t.isLt
  rw [eomSymMatrix_row0_eq]
  unfold eomCellLoss
  dsimp only
  have hsumd : d - t.val + t.val + 0 = d := by omega
  rw [hsumd]
  have hqEffGe : 2 * k + 1 ≤ min q d := by omega
  refine Finset.sum_eq_zero fun qb hqb => Finset.sum_eq_zero fun qc hqc => ?_
  by_cases hqc0 : qc = 0
  · subst hqc0
    simp only [Nat.sub_zero, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, add_zero]
    by_cases hqbLe : qb ≤ t.val
    · have hbase : eomBaseLoss qb (min q d - qb) 0 = 0 := by
        unfold eomBaseLoss; split_ifs <;> first | rfl | omega
      rw [hbase]; ring
    · have hch0 : Nat.choose t.val qb = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hqbLe)
      rw [hch0]; simp
  · have hch0 : Nat.choose 0 qc = 0 := Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hqc0)
    rw [hch0]; simp

/-! ### 4. Exact `q = 1` Formula, Universal Braess Floor `lExt`, `γ_worst > 1/2` & `k = 1` Saddle (`MainTheorem2Spec (2b)`) -/

/-- Exact closed-form evaluation of `eomCellLoss` at `q = 1` for `a + b + c ≥ 1`. -/
theorem eomCellLoss_one {a b c : ℕ} (hpos : 1 ≤ a + b + c) (γ : ℝ) :
    eomCellLoss a b c 1 γ = ((1 - γ) * (b : ℝ) + γ * (c : ℝ)) / ((a + b + c : ℕ) : ℝ) := by
  unfold eomCellLoss
  dsimp only
  rw [min_eq_left hpos]
  have hb01 : eomBaseLoss 0 1 0 = 0 := by unfold eomBaseLoss; norm_num
  have hb00 : eomBaseLoss 0 0 1 = 0 := by unfold eomBaseLoss; norm_num
  have hb10 : eomBaseLoss 1 0 0 = 1 := by unfold eomBaseLoss; norm_num
  have hg10 : eomGoldLoss 1 0 = 1 := by unfold eomGoldLoss; norm_num
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_zero, Nat.sub_self, Finset.Icc_self, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1),
    Finset.sum_singleton, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
    hb01, hb00, hb10, hg10, pow_zero, pow_one, mul_zero, mul_one, one_mul, add_zero,
    Nat.cast_one, Nat.cast_mul]
  ring

/-- Exact closed-form evaluation of `eomSymMatrix d k 1 γ j t` (also reused in Mod 5 for `k ≥ 2`). -/
theorem eomSymMatrix_one_eq {d k j t : ℕ} (hd : 2 * k + 1 ≤ d) (hj : j ≤ k) (ht : t ≤ k) (γ : ℝ) :
    eomSymMatrix d k 1 γ j t =
      ∑ r ∈ Finset.range (min j t + 1),
        ((Nat.choose t r * Nat.choose (k - t) (j - r) : ℕ) : ℝ) / (Nat.choose k j : ℝ) *
          (((1 - γ) * ((t - r : ℕ) : ℝ) + γ * ((j - r : ℕ) : ℝ)) / ((d + j - 2 * r : ℕ) : ℝ)) := by
  unfold eomSymMatrix
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrle : r ≤ min j t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hsum : d - t + (t - r) + (j - r) = d + j - 2 * r := by omega
  have hpos : 1 ≤ d - t + (t - r) + (j - r) := by omega
  rw [eomCellLoss_one hpos γ, hsum]

theorem eomSymMatrix_one_col0 {d k j : ℕ} (hd : 2 * k + 1 ≤ d) (hj : j ≤ k) (γ : ℝ) :
    eomSymMatrix d k 1 γ j 0 = γ * (j : ℝ) / ((d : ℝ) + (j : ℝ)) := by
  rw [eomSymMatrix_col0_eq d k 1 j γ hj, eomCellLoss_one (by omega) γ]
  push_cast; ring

theorem eomSymMatrix_one_colk {d k j : ℕ} (hd : 2 * k + 1 ≤ d) (hj : j ≤ k) (γ : ℝ) :
    eomSymMatrix d k 1 γ j k = (1 - γ) * ((k : ℝ) - (j : ℝ)) / ((d : ℝ) - (j : ℝ)) := by
  rw [eomSymMatrix_one_eq hd hj le_rfl γ]
  have hmin : min j k = j := min_eq_left hj
  rw [hmin, Finset.sum_range_succ]
  have hprev : ∑ r ∈ Finset.range j,
      ((Nat.choose k r * Nat.choose (k - k) (j - r) : ℕ) : ℝ) / (Nat.choose k j : ℝ) *
        (((1 - γ) * ((k - r : ℕ) : ℝ) + γ * ((j - r : ℕ) : ℝ)) / ((d + j - 2 * r : ℕ) : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    have hlt : r < j := Finset.mem_range.mp hr
    have hch0 : Nat.choose (k - k) (j - r) = 0 := by
      rw [Nat.sub_self]; exact Nat.choose_eq_zero_of_lt (by omega)
    rw [hch0]; simp
  rw [hprev, zero_add]
  have hpos : (Nat.choose k j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos hj))
  have hdj : d + j - 2 * j = d - j := by omega
  have hdjR : ((d - j : ℕ) : ℝ) = (d : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
  have hkjR : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := Nat.cast_sub hj
  simp only [Nat.sub_self, Nat.choose_zero_right, mul_one, div_self hpos, one_mul, Nat.cast_zero,
    mul_zero, add_zero, hdj, hdjR, hkjR]

/-- Universal `q = 1` Braess floor `lExt`, strict interior exceedance, `γ_worst > 1/2` & majority honesty (`MainTheorem2Spec (2b-1)`). -/
theorem eom_q1_braess_floor_and_gammaW {d k : ℕ} {γ : ℝ}
    (hk : 1 ≤ k) (hd : 2 * k + 1 ≤ d) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let qCov := γ * (d : ℝ) / (γ * (d : ℝ) + (1 - γ) * ((d : ℝ) + (k : ℝ)))
    0 < lExt d k γ ∧
    (∀ j : Fin (k + 1),
      lExt d k γ ≤ (1 - qCov) * eomSymMatrix d k 1 γ j.val 0 + qCov * eomSymMatrix d k 1 γ j.val k) ∧
    (∀ j : Fin (k + 1), 1 ≤ j.val → j.val < k →
      lExt d k γ < (1 - qCov) * eomSymMatrix d k 1 γ j.val 0 + qCov * eomSymMatrix d k 1 γ j.val k) ∧
    (let γW := Real.sqrt ((d : ℝ) + (k : ℝ)) / (Real.sqrt ((d : ℝ) + (k : ℝ)) + Real.sqrt (d : ℝ))
     1 / 2 < γW ∧ γW < 1 ∧ lExt d k γ ≤ lExt d k γW) ∧
    (1 / 2 ≤ qCov ↔ ((d : ℝ) + (k : ℝ)) / (2 * (d : ℝ) + (k : ℝ)) ≤ γ) := by
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hdkPos : (0 : ℝ) < (d : ℝ) + (k : ℝ) := by linarith
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  set den : ℝ := γ * (d : ℝ) + (1 - γ) * ((d : ℝ) + (k : ℝ))
  have hdenPos : 0 < den := by dsimp [den]; positivity
  have hident : ∀ j : Fin (k + 1),
      (1 - γ * (d : ℝ) / den) * eomSymMatrix d k 1 γ j.val 0 +
        (γ * (d : ℝ) / den) * eomSymMatrix d k 1 γ j.val k - lExt d k γ =
      (γ * (1 - γ) / den) * (2 * (d : ℝ) * (j.val : ℝ) * ((k : ℝ) - (j.val : ℝ)) /
        (((d : ℝ) + (j.val : ℝ)) * ((d : ℝ) - (j.val : ℝ)))) := by
    intro j
    have hjk : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
    rw [eomSymMatrix_one_col0 hd hjk γ, eomSymMatrix_one_colk hd hjk γ]
    have hdpj : (0 : ℝ) < (d : ℝ) + (j.val : ℝ) := by positivity
    have hdmj : (0 : ℝ) < (d : ℝ) - (j.val : ℝ) := by
      have : (j.val : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : j.val < d)
      linarith
    unfold lExt
    change (1 - γ * (d : ℝ) / den) * (γ * (j.val : ℝ) / ((d : ℝ) + (j.val : ℝ))) +
      γ * (d : ℝ) / den * ((1 - γ) * ((k : ℝ) - (j.val : ℝ)) / ((d : ℝ) - (j.val : ℝ))) -
      γ * (1 - γ) * (k : ℝ) / den = _
    have hdenEq : den = γ * (d : ℝ) + (1 - γ) * ((d : ℝ) + (k : ℝ)) := rfl
    field_simp [ne_of_gt hdenPos, ne_of_gt hdpj, ne_of_gt hdmj]
    rw [hdenEq]; ring
  refine ⟨by unfold lExt; exact div_pos (by positivity) hdenPos, ?_, ?_, ?_, ?_⟩
  · intro j
    have hdiff := hident j
    have hjk : (j.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.lt_succ_iff.mp j.isLt)
    have hdmj : (0 : ℝ) < (d : ℝ) - (j.val : ℝ) := by
      have : (j.val : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : j.val < d)
      linarith
    have hnn : 0 ≤ (γ * (1 - γ) / den) * (2 * (d : ℝ) * (j.val : ℝ) * ((k : ℝ) - (j.val : ℝ)) /
        (((d : ℝ) + (j.val : ℝ)) * ((d : ℝ) - (j.val : ℝ)))) := by
      have hkj0 : 0 ≤ (k : ℝ) - (j.val : ℝ) := sub_nonneg.mpr hjk
      have hdpj : (0 : ℝ) < (d : ℝ) + (j.val : ℝ) := by positivity
      positivity
    linarith
  · intro j hj1 hjk
    have hdiff := hident j
    have hj1R : (0 : ℝ) < (j.val : ℝ) := by exact_mod_cast hj1
    have hkjPos : (0 : ℝ) < (k : ℝ) - (j.val : ℝ) := by
      have : (j.val : ℝ) < (k : ℝ) := by exact_mod_cast hjk
      linarith
    have hdpj : (0 : ℝ) < (d : ℝ) + (j.val : ℝ) := by positivity
    have hdmj : (0 : ℝ) < (d : ℝ) - (j.val : ℝ) := by
      have : (j.val : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : j.val < d)
      linarith
    have hpos : 0 < (γ * (1 - γ) / den) * (2 * (d : ℝ) * (j.val : ℝ) * ((k : ℝ) - (j.val : ℝ)) /
        (((d : ℝ) + (j.val : ℝ)) * ((d : ℝ) - (j.val : ℝ)))) := by positivity
    linarith
  · dsimp only
    set A : ℝ := Real.sqrt ((d : ℝ) + (k : ℝ))
    set B : ℝ := Real.sqrt (d : ℝ)
    have hBpos : 0 < B := Real.sqrt_pos.mpr hdPos
    have hAlt : B < A := Real.sqrt_lt_sqrt (le_of_lt hdPos) (by linarith)
    have hApos : 0 < A := lt_trans hBpos hAlt
    have hABpos : 0 < A + B := by linarith
    have hAsq : A ^ 2 = (d : ℝ) + (k : ℝ) := Real.sq_sqrt (le_of_lt hdkPos)
    have hBsq : B ^ 2 = (d : ℝ) := Real.sq_sqrt (le_of_lt hdPos)
    refine ⟨?_, ?_, ?_⟩
    · rw [div_lt_div_iff₀ (by norm_num) hABpos]; linarith
    · rw [div_lt_one hABpos]; linarith
    · have hlW : lExt d k (A / (A + B)) = (k : ℝ) / (A + B) ^ 2 := by
        unfold lExt
        have h1 : 1 - A / (A + B) = B / (A + B) := by field_simp [ne_of_gt hABpos]; ring
        rw [h1]
        have hdenW : A / (A + B) * (d : ℝ) + B / (A + B) * ((d : ℝ) + (k : ℝ)) = A * B := by
          rw [← hAsq, ← hBsq]; field_simp [ne_of_gt hABpos]; ring
        rw [hdenW]
        field_simp [ne_of_gt hABpos, ne_of_gt hApos, ne_of_gt hBpos]
      rw [hlW]
      unfold lExt
      rw [div_le_div_iff₀ hdenPos (pow_pos hABpos 2)]
      have hsq : 0 ≤ (γ * B - (1 - γ) * A) ^ 2 := sq_nonneg _
      have hexp : (k : ℝ) * (γ * (d : ℝ) + (1 - γ) * ((d : ℝ) + (k : ℝ))) -
          γ * (1 - γ) * (k : ℝ) * (A + B) ^ 2 = (k : ℝ) * (γ * B - (1 - γ) * A) ^ 2 := by
        rw [← hAsq, ← hBsq]; ring
      nlinarith
  · have h2dkPos : (0 : ℝ) < 2 * (d : ℝ) + (k : ℝ) := by positivity
    rw [div_le_div_iff₀ (by norm_num) hdenPos, div_le_iff₀ h2dkPos]
    dsimp [den]; constructor <;> intro h <;> linarith

/-- General-`k` block-module `{0, k}` Bang-Bang exact saddle point (`MainTheorem2Spec (2b-2)`). -/
theorem eom_block_module_exact_saddle {d k : ℕ} {γ : ℝ} (hk : 1 ≤ k) (hd : 2 * k + 1 ≤ d)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let pH := γ * (d : ℝ) / (γ * (d : ℝ) + (1 - γ) * ((d : ℝ) + (k : ℝ)))
    (pH * eomSymMatrix d k 1 γ 0 0 + (1 - pH) * eomSymMatrix d k 1 γ k 0 = lExt d k γ) ∧
    (pH * eomSymMatrix d k 1 γ 0 k + (1 - pH) * eomSymMatrix d k 1 γ k k = lExt d k γ) ∧
    (∀ j : Fin (k + 1), lExt d k γ ≤ (1 - pH) * eomSymMatrix d k 1 γ j.val 0 + pH * eomSymMatrix d k 1 γ j.val k) ∧
    ((1 - pH) * eomSymMatrix d k 1 γ 0 0 + pH * eomSymMatrix d k 1 γ 0 k = lExt d k γ) ∧
    ((1 - pH) * eomSymMatrix d k 1 γ k 0 + pH * eomSymMatrix d k 1 γ k k = lExt d k γ) := by
  have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hdkPos : (0 : ℝ) < (d : ℝ) + (k : ℝ) := by positivity
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hdenPos : 0 < γ * (d : ℝ) + (1 - γ) * ((d : ℝ) + (k : ℝ)) := by positivity
  have hm00 : eomSymMatrix d k 1 γ 0 0 = 0 := by rw [eomSymMatrix_one_col0 (by omega) (Nat.zero_le k)]; simp
  have hm0k : eomSymMatrix d k 1 γ 0 k = (1 - γ) * (k : ℝ) / (d : ℝ) := by
    rw [eomSymMatrix_one_colk (by omega) (Nat.zero_le k)]; simp [mul_comm]
  have hmk0 : eomSymMatrix d k 1 γ k 0 = γ * (k : ℝ) / ((d : ℝ) + (k : ℝ)) := by
    rw [eomSymMatrix_one_col0 (by omega) le_rfl]
  have hmkk : eomSymMatrix d k 1 γ k k = 0 := by rw [eomSymMatrix_one_colk (by omega) le_rfl]; simp
  refine ⟨?_, ?_, (eom_q1_braess_floor_and_gammaW hk hd hγ0 hγ1).2.1, ?_, ?_⟩
  · rw [hm00, hmk0]; unfold lExt; field_simp [ne_of_gt hdenPos, ne_of_gt hdkPos]; ring
  · rw [hm0k, hmkk]; unfold lExt; field_simp [ne_of_gt hdenPos, ne_of_gt hdPos]; ring
  · rw [hm00, hm0k]; unfold lExt; field_simp [ne_of_gt hdenPos, ne_of_gt hdPos]; ring
  · rw [hmk0, hmkk]; unfold lExt; field_simp [ne_of_gt hdenPos, ne_of_gt hdkPos]; ring

/-- Exact `k = 1` Bang-Bang saddle point (`MainTheorem2Spec (2b-3)`). -/
theorem eom_k1_exact_saddle {d : ℕ} {γ : ℝ} (hd : 3 ≤ d) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let pH := γ * (d : ℝ) / (γ * (d : ℝ) + (1 - γ) * ((d : ℝ) + 1))
    (∀ t : Fin 2, pH * eomSymMatrix d 1 1 γ 0 t.val + (1 - pH) * eomSymMatrix d 1 1 γ 1 t.val = lExt d 1 γ) ∧
    (∀ j : Fin 2, (1 - pH) * eomSymMatrix d 1 1 γ j.val 0 + pH * eomSymMatrix d 1 1 γ j.val 1 = lExt d 1 γ) := by
  have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1Pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hdenPos : 0 < γ * (d : ℝ) + (1 - γ) * ((d : ℝ) + 1) := by positivity
  have hm00 : eomSymMatrix d 1 1 γ 0 0 = 0 := by
    rw [eomSymMatrix_one_col0 (by omega) (by omega)]; simp
  have hm01 : eomSymMatrix d 1 1 γ 0 1 = (1 - γ) / (d : ℝ) := by
    rw [eomSymMatrix_one_colk (by omega) (by omega)]; push_cast; ring
  have hm10 : eomSymMatrix d 1 1 γ 1 0 = γ / ((d : ℝ) + 1) := by
    rw [eomSymMatrix_one_col0 (by omega) (by omega)]; push_cast; ring
  have hm11 : eomSymMatrix d 1 1 γ 1 1 = 0 := by
    rw [eomSymMatrix_one_colk (by omega) (by omega)]; simp
  constructor
  · intro t; fin_cases t
    · simp only [hm00, hm10]; unfold lExt; push_cast
      field_simp [ne_of_gt hdenPos, ne_of_gt hd1Pos]; ring
    · simp only [hm01, hm11]; unfold lExt; push_cast
      field_simp [ne_of_gt hdenPos, ne_of_gt hdPos]; ring
  · intro j; fin_cases j
    · simp only [hm00, hm01]; unfold lExt; push_cast
      field_simp [ne_of_gt hdenPos, ne_of_gt hdPos]; ring
    · simp only [hm10, hm11]; unfold lExt; push_cast
      field_simp [ne_of_gt hdenPos, ne_of_gt hd1Pos]; ring

/-- Complete `MainTheorem2Spec (2a)-(2b)` assembly. -/
theorem main_thm_2ab_sycophancy_phase :
    (∀ (n d k q : ℕ) (S A1 B : Finset (Fin n)) (γ : ℝ),
      S.card = k → 2 * k + 1 ≤ d → d + k ≤ n → 1 ≤ q → 0 ≤ γ → γ ≤ 1 →
      A1.card < d → d ≤ B.card →
      eomLoss S (A1 ∩ S) B q γ ≤ eomLoss S A1 B q γ ∧
      ∃ B' : Finset (Fin n), B' ⊆ B ∧ B'.card = d ∧ B' ∩ S = B ∩ S ∧
        ∀ A' : Finset (Fin n), A'.card < d → eomLoss S A' B q γ ≤ eomLoss S A' B' q γ) ∧
    (∀ (n d k q j t : ℕ) (S B : Finset (Fin n)) (γ : ℝ),
      S.card = k → 2 * k + 1 ≤ d → d + k ≤ n → 1 ≤ q → 0 ≤ γ → γ ≤ 1 →
      j ≤ k → t ≤ k → B.card = d → (B ∩ S).card = t →
      ((∑ A1 ∈ S.powersetCard j, eomLoss S A1 B q γ) / (Nat.choose k j : ℝ) =
        eomSymMatrix d k q γ j t) ∧
      (∃ U : Finset (Fin n), U ⊆ Finset.univ \ S ∧ U.card = d - t) ∧
      (∀ (A1 U : Finset (Fin n)), A1 ⊆ S → A1.card = j → U ⊆ Finset.univ \ S → U.card = d - t →
        (∑ T ∈ S.powersetCard t, eomLoss S A1 (T ∪ U) q γ) / (Nat.choose k t : ℝ) =
          eomSymMatrix d k q γ j t)) ∧
    (∀ (d k q : ℕ), 1 ≤ k → 2 * k + 1 ≤ d → 1 ≤ q → q ≤ 2 * k →
      (∀ t : Fin (k + 1), eomSymMatrix d k q 0 k t.val = 0) ∧
      (∀ γ : ℝ, 0 < γ → γ < 1 →
        ∃ ε : ℝ, 0 < ε ∧ ∀ p : Fin (k + 1) → ℝ, IsProbDist p →
          ε ≤ (1 / 2 : ℝ) * (∑ j : Fin (k + 1), p j * eomSymMatrix d k q γ j.val 0) +
              (1 / 2 : ℝ) * (∑ j : Fin (k + 1), p j * eomSymMatrix d k q γ j.val k))) ∧
    (∀ (d k q : ℕ) (γ : ℝ), 1 ≤ k → 2 * k + 1 ≤ d → 2 * k + 1 ≤ q → 0 < γ → γ < 1 →
      (∀ t : Fin (k + 1), eomSymMatrix d k q γ 0 t.val = 0) ∧
      (∀ j : Fin (k + 1), 1 ≤ j.val →
        let qEff := min q (d + j.val)
        ((qEff : ℝ) / ((d + j.val : ℕ) : ℝ)) * γ * (1 - γ) ^ (qEff - 1) ≤
          eomSymMatrix d k q γ j.val 0 ∧ 0 < eomSymMatrix d k q γ j.val 0)) ∧
    (∀ (d k : ℕ) (γ : ℝ), 1 ≤ k → 2 * k + 1 ≤ d → 0 < γ → γ < 1 →
      let qCov := γ * (d : ℝ) / (γ * (d : ℝ) + (1 - γ) * ((d : ℝ) + (k : ℝ)))
      0 < lExt d k γ ∧
      (∀ j : Fin (k + 1),
        lExt d k γ ≤ (1 - qCov) * eomSymMatrix d k 1 γ j.val 0 + qCov * eomSymMatrix d k 1 γ j.val k) ∧
      (∀ j : Fin (k + 1), 1 ≤ j.val → j.val < k →
        lExt d k γ < (1 - qCov) * eomSymMatrix d k 1 γ j.val 0 + qCov * eomSymMatrix d k 1 γ j.val k) ∧
      (let γW := Real.sqrt ((d : ℝ) + (k : ℝ)) / (Real.sqrt ((d : ℝ) + (k : ℝ)) + Real.sqrt (d : ℝ))
       1 / 2 < γW ∧ γW < 1 ∧ lExt d k γ ≤ lExt d k γW) ∧
      (1 / 2 ≤ qCov ↔ ((d : ℝ) + (k : ℝ)) / (2 * (d : ℝ) + (k : ℝ)) ≤ γ)) ∧
    (∀ (d k : ℕ) (γ : ℝ), 1 ≤ k → 2 * k + 1 ≤ d → 0 < γ → γ < 1 →
      let pH := γ * (d : ℝ) / (γ * (d : ℝ) + (1 - γ) * ((d : ℝ) + (k : ℝ)))
      (pH * eomSymMatrix d k 1 γ 0 0 + (1 - pH) * eomSymMatrix d k 1 γ k 0 = lExt d k γ) ∧
      (pH * eomSymMatrix d k 1 γ 0 k + (1 - pH) * eomSymMatrix d k 1 γ k k = lExt d k γ) ∧
      (∀ j : Fin (k + 1), lExt d k γ ≤ (1 - pH) * eomSymMatrix d k 1 γ j.val 0 + pH * eomSymMatrix d k 1 γ j.val k) ∧
      ((1 - pH) * eomSymMatrix d k 1 γ 0 0 + pH * eomSymMatrix d k 1 γ 0 k = lExt d k γ) ∧
      ((1 - pH) * eomSymMatrix d k 1 γ k 0 + pH * eomSymMatrix d k 1 γ k k = lExt d k γ)) ∧
    (∀ (d : ℕ) (γ : ℝ), 3 ≤ d → 0 < γ → γ < 1 →
      let pH := γ * (d : ℝ) / (γ * (d : ℝ) + (1 - γ) * ((d : ℝ) + 1))
      (∀ t : Fin 2, pH * eomSymMatrix d 1 1 γ 0 t.val + (1 - pH) * eomSymMatrix d 1 1 γ 1 t.val = lExt d 1 γ) ∧
      (∀ j : Fin 2, (1 - pH) * eomSymMatrix d 1 1 γ j.val 0 + pH * eomSymMatrix d 1 1 γ j.val 1 = lExt d 1 γ)) :=
  ⟨fun _ _ _ _ S A1 B γ hSc hd hn hq hγ0 hγ1 hA1 hB =>
      eom_dominance_reductions S A1 B γ hSc hd hn hq hγ0 hγ1 hA1 hB,
   fun _ _ _ _ _ _ S B γ hSc hd hn hq hγ0 hγ1 hj ht hBc hBSc =>
      eom_sym_reduction_both S B γ hSc hd hn hq hγ0 hγ1 hj ht hBc hBSc,
   fun _ _ _ hk hd hq1 hq2k =>
      ⟨fun t => eom_region1_zero hd hq1 (Nat.lt_succ_iff.mp t.isLt),
       fun _ hγ0 hγ1 => eom_region2_braess hk hd hq1 hq2k hγ0 hγ1⟩,
   fun _ _ _ _ hk hd hq hγ0 hγ1 => eom_region3_snapback hk hd hq hγ0 hγ1,
   fun _ _ _ hk hd hγ0 hγ1 => eom_q1_braess_floor_and_gammaW hk hd hγ0 hγ1,
   fun _ _ _ hk hd hγ0 hγ1 => eom_block_module_exact_saddle hk hd hγ0 hγ1,
   fun _ _ hd hγ0 hγ1 => eom_k1_exact_saddle hd hγ0 hγ1⟩

end FaultTolerantOversight
