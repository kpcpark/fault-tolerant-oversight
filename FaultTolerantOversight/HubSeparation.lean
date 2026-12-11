module

public import FaultTolerantOversight.Statement
public import FaultTolerantOversight.KyFanLP
public import FaultTolerantOversight.MinimaxCore
import Mathlib.Tactic

/-!
# Fault-Tolerant Scalable Oversight (`FT-OVERSIGHT`)
## Module 3: Monotone 3-CNF Hub Separation, VoSA/VoD & Adaptive PVG Lower Bound (`FaultTolerantOversight/HubSeparation.lean`)

Establishes `MainTheorem1Spec (1c)`:
1. Structural characterization of the monotone 3-CNF Hub `f_m(x) = ∧_{j=1}^m (x_0 ∨ x_{2j+1} ∨ x_{2j+2})`
   at `z = 1^{2m+1}`: minimal sensitive blocks `B_j = {0, 2j+1, 2j+2}` and exact separation `d = 3`.
2. Zero separation at `k = 0` (`Δ_1^{PVG,*} = 1`), and exact `k = 1` 1-query minimax
   `Δ_1^{PVG,*} = max((1 + 2γ)/(2m + 1), γ)` via primal construction and explicit Farkas dual.
3. Exact Naive Always-Trust (`r = p`) value `max((1 + 2γ)/(2m + 1), 2γ - 1)`, exact Value of
   Selective Abstention (`(2m + 1)/4` for `m ≥ 2`, `1` at `m = 1`), Debate gap `(1 + 2γ)/3`,
   and Value of Debate `(2m + 1)/3` at `γ = 0`.
4. Adaptive multi-query PVG lower bound `Δ_q^{PVG}(f_m, 1^{2m+1}; 1, 0) ≤ min(1, q / m)`.
-/

@[expose] public section

namespace FaultTolerantOversight

open Finset

/-! ### 1. Hub Coordinates, Minimal Sensitive Blocks & Exact Separation `d = 3` -/

/-- The all-ones reference input on `2m + 1` coordinates. -/
def hubRef (m : ℕ) : BitVecN (2 * m + 1) := fun _ => true

/-- Central hub coordinate `0 : Fin (2m + 1)`. -/
def hubCoord (m : ℕ) : Fin (2 * m + 1) := ⟨0, Nat.zero_lt_succ (2 * m)⟩

/-- Left spoke coordinate `2j + 1 : Fin (2m + 1)` of clause `j : Fin m`. -/
def spokeL (m : ℕ) (j : Fin m) : Fin (2 * m + 1) :=
  ⟨2 * j.val + 1, Nat.lt_of_succ_lt (Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 j.isLt))⟩

/-- Right spoke coordinate `2j + 2 : Fin (2m + 1)` of clause `j : Fin m`. -/
def spokeR (m : ℕ) (j : Fin m) : Fin (2 * m + 1) :=
  ⟨2 * j.val + 2, Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 j.isLt)⟩

/-- Clause block `B_j = {0, 2j + 1, 2j + 2}` for `j : Fin m`. -/
def hubBlock (m : ℕ) (j : Fin m) : Finset (Fin (2 * m + 1)) :=
  {hubCoord m, spokeL m j, spokeR m j}

lemma hubCoord_ne_spokeL (m : ℕ) (j : Fin m) : hubCoord m ≠ spokeL m j := by
  intro h; have := congrArg Fin.val h; dsimp [hubCoord, spokeL] at this; omega

lemma hubCoord_ne_spokeR (m : ℕ) (j : Fin m) : hubCoord m ≠ spokeR m j := by
  intro h; have := congrArg Fin.val h; dsimp [hubCoord, spokeR] at this; omega

lemma spokeL_ne_spokeR (m : ℕ) (j1 j2 : Fin m) : spokeL m j1 ≠ spokeR m j2 := by
  intro h; have := congrArg Fin.val h; dsimp [spokeL, spokeR] at this; omega

lemma spokeL_injective (m : ℕ) : Function.Injective (spokeL m) := by
  intro j1 j2 h
  have hv : 2 * j1.val + 1 = 2 * j2.val + 1 := congrArg Fin.val h
  exact Fin.ext (by omega)

lemma spokeR_injective (m : ℕ) : Function.Injective (spokeR m) := by
  intro j1 j2 h
  have hv : 2 * j1.val + 2 = 2 * j2.val + 2 := congrArg Fin.val h
  exact Fin.ext (by omega)

lemma hubBlock_card (m : ℕ) (j : Fin m) : (hubBlock m j).card = 3 := by
  unfold hubBlock
  have h1 : hubCoord m ∉ ({spokeL m j, spokeR m j} : Finset _) := by
    simp [hubCoord_ne_spokeL, hubCoord_ne_spokeR]
  have h2 : spokeL m j ≠ spokeR m j := spokeL_ne_spokeR m j j
  rw [Finset.card_insert_of_notMem h1, Finset.card_pair h2]

lemma mem_hubBlock_iff (m : ℕ) (j : Fin m) (i : Fin (2 * m + 1)) :
    i ∈ hubBlock m j ↔ i = hubCoord m ∨ i = spokeL m j ∨ i = spokeR m j := by
  simp [hubBlock]

lemma hubBlock_injective (m : ℕ) : Function.Injective (hubBlock m) := by
  intro j1 j2 h
  have hmem : spokeL m j1 ∈ hubBlock m j2 := h ▸ by simp [hubBlock]
  rcases (mem_hubBlock_iff m j2 _).mp hmem with h0 | hL | hR
  · exact absurd h0.symm (hubCoord_ne_spokeL m j1)
  · exact spokeL_injective m hL
  · exact absurd hR (spokeL_ne_spokeR m j1 j2)

lemma hub_coord_cases (m : ℕ) (i : Fin (2 * m + 1)) :
    i = hubCoord m ∨ ∃ j : Fin m, i = spokeL m j ∨ i = spokeR m j := by
  by_cases h0 : i.val = 0
  · exact Or.inl (Fin.ext h0)
  · right
    have hjlt : (i.val - 1) / 2 < m := by omega
    refine ⟨⟨(i.val - 1) / 2, hjlt⟩, ?_⟩
    by_cases hodd : (i.val - 1) % 2 = 0
    · left; apply Fin.ext; dsimp [spokeL]; omega
    · right; apply Fin.ext; dsimp [spokeR]; omega

lemma hub_sum_coords (m : ℕ) (f : Fin (2 * m + 1) → ℝ) :
    ∑ i : Fin (2 * m + 1), f i =
      f (hubCoord m) + ∑ j : Fin m, (f (spokeL m j) + f (spokeR m j)) := by
  set SL : Finset (Fin (2 * m + 1)) := Finset.univ.image (spokeL m)
  set SR : Finset (Fin (2 * m + 1)) := Finset.univ.image (spokeR m)
  have hdisjLR : Disjoint SL SR := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    rcases Finset.mem_image.mp hxL with ⟨j1, _, rfl⟩
    rcases Finset.mem_image.mp hxR with ⟨j2, _, h⟩
    exact spokeL_ne_spokeR m j1 j2 h.symm
  have h0not : hubCoord m ∉ SL ∪ SR := by
    simp only [Finset.mem_union, SL, SR, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
    exact ⟨fun j h => hubCoord_ne_spokeL m j h.symm, fun j h => hubCoord_ne_spokeR m j h.symm⟩
  have huniv : (Finset.univ : Finset (Fin (2 * m + 1))) = insert (hubCoord m) (SL ∪ SR) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, SL, SR, Finset.mem_image,
      true_and, true_iff]
    rcases hub_coord_cases m i with rfl | ⟨j, rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨j, rfl⟩)
    · exact Or.inr (Or.inr ⟨j, rfl⟩)
  rw [huniv, Finset.sum_insert h0not, Finset.sum_union hdisjLR,
    Finset.sum_image (fun a _ b _ h => spokeL_injective m h),
    Finset.sum_image (fun a _ b _ h => spokeR_injective m h),
    Finset.sum_add_distrib]

lemma hubCNF_hubRef (m : ℕ) : hubCNF m (hubRef m) = true := by
  simp [hubCNF, hubRef]

lemma mem_sensitiveBlocks_hubCNF_iff (m : ℕ) (B : Finset (Fin (2 * m + 1))) :
    B ∈ sensitiveBlocks (hubCNF m) (hubRef m) ↔ ∃ j : Fin m, hubBlock m j ⊆ B := by
  rw [sensitiveBlocks, Finset.mem_filter, hubCNF_hubRef]
  simp only [Finset.mem_univ, true_and, hubCNF, ne_eq, decide_eq_true_eq, not_forall, not_or]
  constructor
  · rintro ⟨j, h0, hL, hR⟩
    have hm0 : hubCoord m ∈ B := by
      by_contra h; exact h0 (by simpa [xorSet, hubRef, hubCoord] using h)
    have hmL : spokeL m j ∈ B := by
      by_contra h; exact hL (by simpa [xorSet, hubRef, spokeL] using h)
    have hmR : spokeR m j ∈ B := by
      by_contra h; exact hR (by simpa [xorSet, hubRef, spokeR] using h)
    refine ⟨j, fun i hi => ?_⟩
    rcases (mem_hubBlock_iff m j i).mp hi with rfl | rfl | rfl <;> assumption
  · rintro ⟨j, hsub⟩
    have hm0 : hubCoord m ∈ B := hsub (by simp [hubBlock])
    have hmL : spokeL m j ∈ B := hsub (by simp [hubBlock])
    have hmR : spokeR m j ∈ B := hsub (by simp [hubBlock])
    refine ⟨j, ?_, ?_, ?_⟩
    · simpa [xorSet, hubRef, hubCoord] using hm0
    · simpa [xorSet, hubRef, spokeL] using hmL
    · simpa [xorSet, hubRef, spokeR] using hmR

lemma hubBlock_mem_sensitiveBlocks (m : ℕ) (j : Fin m) :
    hubBlock m j ∈ sensitiveBlocks (hubCNF m) (hubRef m) :=
  (mem_sensitiveBlocks_hubCNF_iff m _).mpr ⟨j, Subset.rfl⟩

lemma sensitiveBlocks_hubCNF_nonempty {m : ℕ} (hm : 1 ≤ m) :
    (sensitiveBlocks (hubCNF m) (hubRef m)).Nonempty :=
  ⟨hubBlock m ⟨0, hm⟩, hubBlock_mem_sensitiveBlocks m ⟨0, hm⟩⟩

lemma hub_instancePromise_valid {m : ℕ} (hm : 1 ≤ m) :
    (instancePromise (hubCNF m) (hubRef m)).Valid := by
  refine ⟨⟨xorSet (hubRef m) (hubBlock m ⟨0, hm⟩), ?_⟩, ⟨hubRef m, Finset.mem_singleton_self _⟩, ?_⟩
  · simp only [instancePromise, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Finset.mem_filter.mp (hubBlock_mem_sensitiveBlocks m ⟨0, hm⟩)).2
  · rw [Finset.disjoint_right]
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    simp [instancePromise]

lemma hub_instancePromise_exactSep {m : ℕ} (hm : 1 ≤ m) :
    (instancePromise (hubCNF m) (hubRef m)).HasExactSep 3 := by
  refine ⟨?_, xorSet (hubRef m) (hubBlock m ⟨0, hm⟩), ?_, hubRef m, Finset.mem_singleton_self _, ?_⟩
  · intro u hu v hv
    rw [Finset.mem_singleton.mp hv]
    have hBm : disagreeSet u (hubRef m) ∈ sensitiveBlocks (hubCNF m) (hubRef m) := by
      have huEq : xorSet (hubRef m) (disagreeSet u (hubRef m)) = u := by
        funext i; unfold xorSet disagreeSet
        by_cases h : u i = hubRef m i
        · simp [h]
        · have hne : (!hubRef m i) = u i := (bool_eq_not_of_ne h).symm
          simp [h, hne]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [huEq]; exact (Finset.mem_filter.mp hu).2⟩
    rcases (mem_sensitiveBlocks_hubCNF_iff m _).mp hBm with ⟨j, hsub⟩
    have hc := Finset.card_le_card hsub
    rw [hubBlock_card] at hc
    exact hc
  · simp only [instancePromise, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Finset.mem_filter.mp (hubBlock_mem_sensitiveBlocks m ⟨0, hm⟩)).2
  · unfold hammingDist
    have hdis : disagreeSet (xorSet (hubRef m) (hubBlock m ⟨0, hm⟩)) (hubRef m) =
        hubBlock m ⟨0, hm⟩ := by
      ext i; unfold disagreeSet xorSet; by_cases h : i ∈ hubBlock m ⟨0, hm⟩ <;> simp [h]
    rw [hdis, hubBlock_card]

/-! ### 2. Zero Gap at `k = 0` and Exact 1-Query PVG Minimax at `k = 1` -/

theorem hub_k0_pvg_gap_one {m : ℕ} (hm : 1 ≤ m) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∃ T : OracleTree (2 * m + 1), T.Valid ∧ T.queryDepth ≤ 1 ∧
      PVGAchievesGap (instancePromise (hubCNF m) (hubRef m)) 0 γ T 1 := by
  have hB := sensitiveBlocks_hubCNF_nonempty hm
  let p : Fin (2 * m + 1) → ℝ := fun i => if i = hubCoord m then 1 else 0
  have hpr : FBSPrimalFeasible p p :=
    ⟨⟨fun i => by dsimp [p]; split_ifs <;> norm_num, by simp [p]⟩,
     fun i => ⟨by dsimp [p]; split_ifs <;> norm_num, le_rfl⟩⟩
  obtain ⟨hTV, hTdep, hTgap⟩ := pvg_1query_realize (hubCNF m) (hubRef m) hB γ hγ0 hγ1 p p hpr
  refine ⟨pvgVerifierOfPR (hubRef m) p p, hTV, hTdep, pvgAchievesGap_mono ?_ hTgap⟩
  have hkf : kyFanNorm 0 p = 0 := by
    unfold kyFanNorm
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun S hS => ?_
      have h0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (mem_powersetLe.mp hS).2)
      simp [h0]
    · exact kyFanNorm_nonneg
  have hinf : (sensitiveBlocks (hubCNF m) (hubRef m)).inf' hB
      (fun B => γ * (∑ i ∈ B, p i) + (1 - γ) * trimSum 0 p B) = 1 := by
    have hconst : ∀ B ∈ sensitiveBlocks (hubCNF m) (hubRef m),
        γ * (∑ i ∈ B, p i) + (1 - γ) * trimSum 0 p B = 1 := by
      intro B hBm
      rcases (mem_sensitiveBlocks_hubCNF_iff m B).mp hBm with ⟨j, hsub⟩
      have h0B : hubCoord m ∈ B := hsub (by simp [hubBlock])
      have hsumB : ∑ i ∈ B, p i = 1 := by simp [p, h0B]
      have htrimB : trimSum 0 p B = 1 := by
        unfold trimSum
        apply le_antisymm
        · calc
            _ ≤ ∑ i ∈ B \ ∅, p i := trimSum_le_sum_sdiff (Finset.empty_subset B) le_rfl
            _ = 1 := by simp [hsumB]
        · refine Finset.le_inf' _ _ fun S hS => ?_
          have h0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (mem_powersetLe.mp hS).2)
          simp [h0, hsumB]
      rw [hsumB, htrimB]; ring
    apply le_antisymm
    · obtain ⟨B, hBm⟩ := hB
      exact le_trans (Finset.inf'_le _ hBm) (le_of_eq (hconst B hBm))
    · exact Finset.le_inf' hB _ fun B hBm => le_of_eq (hconst B hBm).symm
  unfold fbsPrimalObj
  rw [hinf, hkf]; linarith

/-- Uniform distribution `(p, r) = (1/(2m+1), 1/(2m+1))` achieves `(1 + 2γ)/(2m + 1)` on Hub `f_m`. -/
lemma hub_uniform_fbsPrimalObj {m : ℕ} (hm : 1 ≤ m) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hB : (sensitiveBlocks (hubCNF m) (hubRef m)).Nonempty) :
    let p : Fin (2 * m + 1) → ℝ := fun _ => (1 : ℝ) / (2 * (m : ℝ) + 1)
    FBSPrimalFeasible p p ∧
      fbsPrimalObj (sensitiveBlocks (hubCNF m) (hubRef m)) hB 1 γ p p =
        (1 + 2 * γ) / (2 * (m : ℝ) + 1) := by
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  have hnpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  let p : Fin (2 * m + 1) → ℝ := fun _ => (1 : ℝ) / (2 * (m : ℝ) + 1)
  have hpr : FBSPrimalFeasible p p := by
    refine ⟨⟨fun _ => by positivity, ?_⟩, fun _ => ⟨by positivity, le_rfl⟩⟩
    simp only [p, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_div]
    push_cast
    exact mul_inv_cancel₀ (ne_of_gt hnpos)
  refine ⟨hpr, ?_⟩
  have hkf : kyFanNorm 1 p = (1 : ℝ) / (2 * (m : ℝ) + 1) := by
    apply le_antisymm
    · unfold kyFanNorm
      refine Finset.sup'_le _ _ fun S hS => ?_
      have hSc : (S.card : ℝ) ≤ 1 := by exact_mod_cast (mem_powersetLe.mp hS).2
      simp only [p, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      exact div_le_div_of_nonneg_right hSc (le_of_lt hnpos)
    · have h1 := sum_le_kyFanNorm (k := 1) (r := p) (S := {hubCoord m}) (by simp)
      simpa [p] using h1
  have hinf : (sensitiveBlocks (hubCNF m) (hubRef m)).inf' hB
      (fun B => γ * (∑ i ∈ B, p i) + (1 - γ) * trimSum 1 p B) =
      (2 + γ) / (2 * (m : ℝ) + 1) := by
    apply le_antisymm
    · let B0 := hubBlock m ⟨0, hm⟩
      have hB0m : B0 ∈ sensitiveBlocks (hubCNF m) (hubRef m) := hubBlock_mem_sensitiveBlocks m ⟨0, hm⟩
      refine le_trans (Finset.inf'_le _ hB0m) ?_
      have hB0c : B0.card = 3 := hubBlock_card m ⟨0, hm⟩
      have hsum0 : ∑ i ∈ B0, p i = 3 / (2 * (m : ℝ) + 1) := by
        simp only [p, Finset.sum_const, hB0c, nsmul_eq_mul, mul_one_div]
        norm_num
      have htrim0 : trimSum 1 p B0 ≤ 2 / (2 * (m : ℝ) + 1) := by
        have hle := trimSum_le_sum_sdiff (k := 1) (r := p) (B := B0) (S := {hubCoord m})
          (Finset.singleton_subset_iff.mpr (by simp [B0, hubBlock])) (by simp)
        have hcard : (B0 \ {hubCoord m}).card = 2 := by
          have hsub : ({hubCoord m} : Finset _) ⊆ B0 :=
            Finset.singleton_subset_iff.mpr (by simp [B0, hubBlock])
          have hs := Finset.card_sdiff_add_card_eq_card hsub
          rw [hB0c, Finset.card_singleton] at hs; omega
        refine le_trans hle ?_
        simp only [p, Finset.sum_const, hcard, nsmul_eq_mul, mul_one_div]
        norm_num
      rw [hsum0]
      have h2 := mul_le_mul_of_nonneg_left htrim0 h1γ
      have hlin : γ * (3 / (2 * (m : ℝ) + 1)) + (1 - γ) * (2 / (2 * (m : ℝ) + 1)) =
          (2 + γ) / (2 * (m : ℝ) + 1) := by ring
      linarith
    · refine Finset.le_inf' hB _ fun B hBm => ?_
      rcases (mem_sensitiveBlocks_hubCNF_iff m B).mp hBm with ⟨j, hsub⟩
      have hBc : 3 ≤ B.card := by
        have := Finset.card_le_card hsub; rw [hubBlock_card] at this; exact this
      have hsumB : 3 / (2 * (m : ℝ) + 1) ≤ ∑ i ∈ B, p i := by
        simp only [p, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hBc) (le_of_lt hnpos)
      have htrimB : 2 / (2 * (m : ℝ) + 1) ≤ trimSum 1 p B := by
        unfold trimSum
        refine Finset.le_inf' _ _ fun S hS => ?_
        rcases mem_powersetLe.mp hS with ⟨hSB, hSc⟩
        have hsd : 2 ≤ (B \ S).card := by
          have := Finset.card_sdiff_add_card_eq_card hSB; omega
        simp only [p, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hsd) (le_of_lt hnpos)
      have h1 := mul_le_mul_of_nonneg_left hsumB hγ0
      have h2 := mul_le_mul_of_nonneg_left htrimB h1γ
      have hlin : γ * (3 / (2 * (m : ℝ) + 1)) + (1 - γ) * (2 / (2 * (m : ℝ) + 1)) =
          (2 + γ) / (2 * (m : ℝ) + 1) := by ring
      linarith
  unfold fbsPrimalObj
  rw [hinf, hkf]; ring

/-- Pure base-judge abstention on the hub `(p = δ_0, r = 0)` achieves gap `γ`. -/
lemma hub_abstain_fbsPrimalObj {m : ℕ} {γ : ℝ}
    (hB : (sensitiveBlocks (hubCNF m) (hubRef m)).Nonempty) :
    let p : Fin (2 * m + 1) → ℝ := fun i => if i = hubCoord m then 1 else 0
    let r : Fin (2 * m + 1) → ℝ := fun _ => 0
    FBSPrimalFeasible p r ∧
      fbsPrimalObj (sensitiveBlocks (hubCNF m) (hubRef m)) hB 1 γ p r = γ := by
  let p : Fin (2 * m + 1) → ℝ := fun i => if i = hubCoord m then 1 else 0
  let r : Fin (2 * m + 1) → ℝ := fun _ => 0
  have hpr : FBSPrimalFeasible p r :=
    ⟨⟨fun i => by dsimp [p]; split_ifs <;> norm_num, by simp [p]⟩,
     fun i => ⟨le_rfl, by dsimp [p, r]; split_ifs <;> norm_num⟩⟩
  refine ⟨hpr, ?_⟩
  have hkf : kyFanNorm 1 r = 0 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun S _ => by simp [r]
    · exact kyFanNorm_nonneg
  have hconst : ∀ B ∈ sensitiveBlocks (hubCNF m) (hubRef m),
      γ * (∑ i ∈ B, p i) + (1 - γ) * trimSum 1 r B = γ := by
    intro B hBm
    rcases (mem_sensitiveBlocks_hubCNF_iff m B).mp hBm with ⟨j, hsub⟩
    have h0B : hubCoord m ∈ B := hsub (by simp [hubBlock])
    have hsumB : ∑ i ∈ B, p i = 1 := by simp [p, h0B]
    have htrimB : trimSum 1 r B = 0 := by
      unfold trimSum
      apply le_antisymm
      · calc _ ≤ ∑ i ∈ B \ ∅, r i := trimSum_le_sum_sdiff (Finset.empty_subset B) (Nat.zero_le 1)
          _ = 0 := by simp [r]
      · exact Finset.le_inf' _ _ fun S _ => by simp [r]
    rw [hsumB, htrimB]; ring
  have hinf : (sensitiveBlocks (hubCNF m) (hubRef m)).inf' hB
      (fun B => γ * (∑ i ∈ B, p i) + (1 - γ) * trimSum 1 r B) = γ := by
    apply le_antisymm
    · obtain ⟨B, hBm⟩ := hB
      exact le_trans (Finset.inf'_le _ hBm) (le_of_eq (hconst B hBm))
    · exact Finset.le_inf' hB _ fun B hBm => le_of_eq (hconst B hBm).symm
  unfold fbsPrimalObj
  rw [hinf, hkf]; ring

/-- Explicit Farkas dual certificate upper-bounding `fbsPrimalObj` on Hub `f_m` at `k = 1`. -/
theorem hub_k1_fbs_upper {m : ℕ} (hm : 1 ≤ m) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hB : (sensitiveBlocks (hubCNF m) (hubRef m)).Nonempty)
    (p r : Fin (2 * m + 1) → ℝ) (hpr : FBSPrimalFeasible p r) :
    fbsPrimalObj (sensitiveBlocks (hubCNF m) (hubRef m)) hB 1 γ p r ≤
      max ((1 + 2 * γ) / (2 * (m : ℝ) + 1)) γ := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hnpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  set B_fam := sensitiveBlocks (hubCNF m) (hubRef m)
  set Hblocks : Finset (Finset (Fin (2 * m + 1))) := Finset.univ.image (hubBlock m)
  have hHsub : Hblocks ⊆ B_fam := by
    intro B hBm
    rcases Finset.mem_image.mp hBm with ⟨j, _, rfl⟩
    exact hubBlock_mem_sensitiveBlocks m j
  let μ : Finset (Fin (2 * m + 1)) → ℝ := fun B => if B ∈ Hblocks then 1 / (m : ℝ) else 0
  have hμDist : IsFinsetProbDist B_fam μ := by
    refine ⟨fun B _ => by dsimp [μ]; split_ifs <;> positivity,
      fun B hBnot => by have hne : B ∉ Hblocks := fun h => hBnot (hHsub h); simp [μ, hne], ?_⟩
    have hsum : ∑ B ∈ B_fam, μ B = ∑ B ∈ Hblocks, (1 / (m : ℝ)) := by
      dsimp [μ]
      rw [← Finset.sum_filter]
      have hf : B_fam.filter (fun B => B ∈ Hblocks) = Hblocks := by
        ext B; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hHsub h, h⟩⟩
      rw [hf]
    rw [hsum, Finset.sum_const, Finset.card_image_of_injective _ (hubBlock_injective m),
      Finset.card_fin, nsmul_eq_mul, one_div, mul_inv_cancel₀ (ne_of_gt hmpos)]
  have hsumFilter : ∀ (g : Finset (Fin (2 * m + 1)) → ℝ) (i : Fin (2 * m + 1)),
      ∑ B ∈ B_fam.filter (fun B => i ∈ B), μ B * g B =
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => i ∈ hubBlock m j),
          (1 / (m : ℝ)) * g (hubBlock m j) := by
    intro g i
    have h1 : ∑ B ∈ B_fam.filter (fun B => i ∈ B), μ B * g B =
        ∑ B ∈ Hblocks.filter (fun B => i ∈ B), (1 / (m : ℝ)) * g B := by
      have hterm : ∀ B ∈ B_fam.filter (fun B => i ∈ B),
          μ B * g B = if B ∈ Hblocks then (1 / (m : ℝ)) * g B else 0 := by
        intro B _; dsimp [μ]; split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      congr 1
      ext B
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨_, hi⟩, hH⟩ => ⟨hH, hi⟩, fun ⟨hH, hi⟩ => ⟨⟨hHsub hH, hi⟩, hH⟩⟩
    rw [h1]
    have hf : Hblocks.filter (fun B => i ∈ B) =
        (Finset.univ.filter (fun j : Fin m => i ∈ hubBlock m j)).image (hubBlock m) := by
      ext B
      simp only [Finset.mem_filter, Hblocks, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, rfl⟩, hi⟩; exact ⟨j, hi, rfl⟩
      · rintro ⟨j, hi, rfl⟩; exact ⟨⟨j, rfl⟩, hi⟩
    rw [hf, Finset.sum_image (fun a _ b _ h => hubBlock_injective m h)]
  have hsumMu0 : ∑ B ∈ B_fam.filter (fun B => hubCoord m ∈ B), μ B = 1 := by
    have h := hsumFilter (fun _ => (1 : ℝ)) (hubCoord m)
    simp only [mul_one] at h
    rw [h]
    have hfilt : Finset.univ.filter (fun j : Fin m => hubCoord m ∈ hubBlock m j) = Finset.univ := by
      ext j; simp [hubBlock]
    rw [hfilt, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_div,
      mul_inv_cancel₀ (ne_of_gt hmpos)]
  have hsumMuSpoke : ∀ (j0 : Fin m) (i : Fin (2 * m + 1)),
      (i = spokeL m j0 ∨ i = spokeR m j0) →
      Finset.univ.filter (fun j : Fin m => i ∈ hubBlock m j) = {j0} := by
    intro j0 i hi
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, mem_hubBlock_iff]
    constructor
    · rintro (h0 | hL | hR)
      · rcases hi with rfl | rfl
        · exact absurd h0.symm (hubCoord_ne_spokeL m j0)
        · exact absurd h0.symm (hubCoord_ne_spokeR m j0)
      · rcases hi with rfl | rfl
        · exact (spokeL_injective m hL).symm
        · exact absurd hL.symm (spokeL_ne_spokeR m j j0)
      · rcases hi with rfl | rfl
        · exact absurd hR (spokeL_ne_spokeR m j0 j)
        · exact (spokeR_injective m hR).symm
    · rintro rfl; exact Or.inr hi
  by_cases hcase : (1 : ℝ) ≤ (2 * (m : ℝ) - 1) * γ
  · -- Regime A: γ ≥ 1/(2m - 1), dual objective = γ
    let α : Fin (2 * m + 1) → ℝ := fun i => if i = hubCoord m then 0 else 1 / (2 * (m : ℝ))
    let β : Finset (Fin (2 * m + 1)) → Fin (2 * m + 1) → ℝ :=
      fun _ i => if i = hubCoord m then 1 else 0
    have hd : FBSDualFeasible B_fam 1 μ α β := by
      refine ⟨hμDist, fun i => ?_, ?_, fun B hBm => ⟨fun i _ => ?_, ?_⟩⟩
      · dsimp [α]; split_ifs
        · exact ⟨le_rfl, zero_le_one⟩
        · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
      · rw [hub_sum_coords]
        have h0 : α (hubCoord m) = 0 := by simp [α]
        have hsp : ∀ j : Fin m, α (spokeL m j) + α (spokeR m j) = 1 / (m : ℝ) := by
          intro j
          simp only [α, (hubCoord_ne_spokeL m j).symm, (hubCoord_ne_spokeR m j).symm, ↓reduceIte]
          field_simp [ne_of_gt hmpos]; ring
        rw [h0, zero_add, Finset.sum_congr rfl fun j _ => hsp j, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul, one_div, mul_inv_cancel₀ (ne_of_gt hmpos)]
        norm_num
      · dsimp [β]; split_ifs <;> norm_num
      · rcases (mem_sensitiveBlocks_hubCNF_iff m B).mp hBm with ⟨j, hsub⟩
        have h0B : hubCoord m ∈ B := hsub (by simp [hubBlock])
        simp [β, h0B]
    have hweak := fbs_weak_duality (Nat.zero_lt_succ (2 * m)) B_fam hB γ hγ0 hγ1 p r hpr μ α β hd
    refine le_trans hweak (le_trans ?_ (le_max_right _ _))
    unfold fbsDualObj
    refine Finset.sup'_le _ _ fun i _ => ?_
    unfold fbsDualCoord
    rcases hub_coord_cases m i with rfl | ⟨j0, hi⟩
    · have hzero : ∑ B ∈ B_fam.filter (fun B => hubCoord m ∈ B), μ B * (1 - β B (hubCoord m)) = 0 := by
        refine Finset.sum_eq_zero fun B _ => ?_; simp [β]
      rw [hsumMu0, hzero]; simp [α]
    · have hfilt := hsumMuSpoke j0 i hi
      have hne0 : i ≠ hubCoord m := by
        rcases hi with rfl | rfl
        · exact (hubCoord_ne_spokeL m j0).symm
        · exact (hubCoord_ne_spokeR m j0).symm
      have hmu1 : ∑ B ∈ B_fam.filter (fun B => i ∈ B), μ B = 1 / (m : ℝ) := by
        have h := hsumFilter (fun _ => (1 : ℝ)) i
        simp only [mul_one] at h; rw [h, hfilt, Finset.sum_singleton]
      have hmu2 : ∑ B ∈ B_fam.filter (fun B => i ∈ B), μ B * (1 - β B i) = 1 / (m : ℝ) := by
        have h := hsumFilter (fun B => 1 - β B i) i
        rw [h, hfilt, Finset.sum_singleton]; simp [β, hne0]
      rw [hmu1, hmu2]
      have hαi : α i = 1 / (2 * (m : ℝ)) := by simp [α, hne0]
      rw [hαi]
      have hpos : (0 : ℝ) ≤ 1 / (m : ℝ) - 1 / (2 * (m : ℝ)) := by
        have : 1 / (m : ℝ) - 1 / (2 * (m : ℝ)) = 1 / (2 * (m : ℝ)) := by field_simp [ne_of_gt hmpos]; ring
        rw [this]; positivity
      rw [max_eq_right hpos]
      have hcalc : γ * (1 / (m : ℝ)) + (1 - γ) * (1 / (m : ℝ) - 1 / (2 * (m : ℝ))) =
          (1 + γ) / (2 * (m : ℝ)) := by field_simp [ne_of_gt hmpos]; ring
      rw [hcalc, div_le_iff₀ (by positivity)]
      linarith
  · -- Regime B: (2m - 1)γ < 1, so γ < 1 and dual objective = (1 + 2γ)/(2m + 1)
    have hlt : (2 * (m : ℝ) - 1) * γ < 1 := lt_of_not_ge hcase
    have h2m1 : (1 : ℝ) ≤ 2 * (m : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hγlt1 : γ < 1 := by nlinarith
    have h1γpos : 0 < 1 - γ := sub_pos.mpr hγlt1
    set bs : ℝ := (1 - (m : ℝ) * γ) / ((1 - γ) * (2 * (m : ℝ) + 1))
    set b0 : ℝ := 1 - 2 * bs
    have hbs0 : 0 ≤ bs := by
      apply div_nonneg _ (mul_nonneg (le_of_lt h1γpos) (le_of_lt hnpos))
      have : (m : ℝ) ≤ 2 * (m : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      nlinarith
    have h2bs1 : 2 * bs ≤ 1 := by
      dsimp [bs]
      rw [mul_div_assoc', div_le_one (mul_pos h1γpos hnpos)]
      nlinarith
    have hbs1 : bs ≤ 1 := by linarith
    have hb00 : 0 ≤ b0 := by dsimp [b0]; linarith
    have hb01 : b0 ≤ 1 := by dsimp [b0]; linarith
    let α : Fin (2 * m + 1) → ℝ := fun _ => 1 / (2 * (m : ℝ) + 1)
    let β : Finset (Fin (2 * m + 1)) → Fin (2 * m + 1) → ℝ :=
      fun B i => if B ∈ Hblocks then (if i = hubCoord m then b0 else bs) else 0
    have hd : FBSDualFeasible B_fam 1 μ α β := by
      refine ⟨hμDist, fun _ => ⟨by positivity, by rw [div_le_one hnpos]; linarith⟩, ?_,
        fun B _ => ⟨fun i _ => ?_, ?_⟩⟩
      · simp only [α, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_div]
        push_cast; rw [mul_inv_cancel₀ (ne_of_gt hnpos)]
      · dsimp [β]; split_ifs
        · exact ⟨hb00, hb01⟩
        · exact ⟨hbs0, hbs1⟩
        · exact ⟨le_rfl, zero_le_one⟩
      · by_cases hBH : B ∈ Hblocks
        · rcases Finset.mem_image.mp hBH with ⟨j, _, rfl⟩
          have h1 : hubCoord m ∉ ({spokeL m j, spokeR m j} : Finset _) := by
            simp [hubCoord_ne_spokeL, hubCoord_ne_spokeR]
          have h2 : spokeL m j ≠ spokeR m j := spokeL_ne_spokeR m j j
          simp only [β, hBH, ↓reduceIte]
          rw [hubBlock, Finset.sum_insert h1, Finset.sum_pair h2]
          simp only [↓reduceIte, (hubCoord_ne_spokeL m j).symm, (hubCoord_ne_spokeR m j).symm]
          dsimp [b0]; push_cast; linarith
        · simp [β, hBH]
    have hweak := fbs_weak_duality (Nat.zero_lt_succ (2 * m)) B_fam hB γ hγ0 hγ1 p r hpr μ α β hd
    refine le_trans hweak (le_trans ?_ (le_max_left _ _))
    unfold fbsDualObj
    refine Finset.sup'_le _ _ fun i _ => ?_
    unfold fbsDualCoord
    rcases hub_coord_cases m i with rfl | ⟨j0, hi⟩
    · have hmu2 : ∑ B ∈ B_fam.filter (fun B => hubCoord m ∈ B), μ B * (1 - β B (hubCoord m)) =
          1 - b0 := by
        rw [hsumFilter (fun B => 1 - β B (hubCoord m)) (hubCoord m)]
        have hfilt : Finset.univ.filter (fun j : Fin m => hubCoord m ∈ hubBlock m j) = Finset.univ := by
          ext j; simp [hubBlock]
        have hterm : ∀ j : Fin m, (1 / (m : ℝ)) * (1 - β (hubBlock m j) (hubCoord m)) =
            (1 / (m : ℝ)) * (1 - b0) := by
          intro j
          have hmH : hubBlock m j ∈ Hblocks := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
          simp [β, hmH]
        rw [hfilt, Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, ← mul_assoc, one_div, mul_inv_cancel₀ (ne_of_gt hmpos), one_mul]
      rw [hsumMu0, hmu2]
      have hdiff : 1 - b0 - α (hubCoord m) = (1 - (2 * (m : ℝ) - 1) * γ) / ((1 - γ) * (2 * (m : ℝ) + 1)) := by
        dsimp [b0, bs, α]
        field_simp [ne_of_gt h1γpos, ne_of_gt hnpos]; ring
      rw [hdiff, max_eq_right (div_nonneg (by linarith) (mul_nonneg (le_of_lt h1γpos) (le_of_lt hnpos)))]
      field_simp [ne_of_gt h1γpos, ne_of_gt hnpos]; ring_nf; exact le_rfl
    · have hfilt := hsumMuSpoke j0 i hi
      have hne0 : i ≠ hubCoord m := by
        rcases hi with rfl | rfl
        · exact (hubCoord_ne_spokeL m j0).symm
        · exact (hubCoord_ne_spokeR m j0).symm
      have hmu1 : ∑ B ∈ B_fam.filter (fun B => i ∈ B), μ B = 1 / (m : ℝ) := by
        have h := hsumFilter (fun _ => (1 : ℝ)) i
        simp only [mul_one] at h; rw [h, hfilt, Finset.sum_singleton]
      have hmu2 : ∑ B ∈ B_fam.filter (fun B => i ∈ B), μ B * (1 - β B i) =
          (1 / (m : ℝ)) * (1 - bs) := by
        rw [hsumFilter (fun B => 1 - β B i) i, hfilt, Finset.sum_singleton]
        have hmH : hubBlock m j0 ∈ Hblocks := Finset.mem_image.mpr ⟨j0, Finset.mem_univ _, rfl⟩
        simp [β, hmH, hne0]
      rw [hmu1, hmu2]
      have hdiff : (1 / (m : ℝ)) * (1 - bs) - α i =
          ((m : ℝ) - γ) / ((m : ℝ) * (1 - γ) * (2 * (m : ℝ) + 1)) := by
        dsimp [bs, α]
        field_simp [ne_of_gt hmpos, ne_of_gt h1γpos, ne_of_gt hnpos]; ring
      have hmγ : 0 ≤ (m : ℝ) - γ := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      rw [hdiff, max_eq_right (div_nonneg hmγ (by positivity))]
      field_simp [ne_of_gt hmpos, ne_of_gt h1γpos, ne_of_gt hnpos]; ring_nf; exact le_rfl

/-! ### 3. Naive Always-Trust (`r = p`), Debate Gap, VoSA & VoD Ratios -/

/-- Hub point mass `(p = δ_0, r = δ_0)` achieves `2γ - 1` under always-trust `r = p`. -/
lemma hub_delta0_fbsPrimalObj {m : ℕ} {γ : ℝ}
    (hB : (sensitiveBlocks (hubCNF m) (hubRef m)).Nonempty) :
    let p : Fin (2 * m + 1) → ℝ := fun i => if i = hubCoord m then 1 else 0
    IsProbDist p ∧
      fbsPrimalObj (sensitiveBlocks (hubCNF m) (hubRef m)) hB 1 γ p p = 2 * γ - 1 := by
  let p : Fin (2 * m + 1) → ℝ := fun i => if i = hubCoord m then 1 else 0
  have hp : IsProbDist p := ⟨fun i => by dsimp [p]; split_ifs <;> norm_num, by simp [p]⟩
  refine ⟨hp, ?_⟩
  have hkf : kyFanNorm 1 p = 1 := by
    apply le_antisymm
    · unfold kyFanNorm
      refine Finset.sup'_le _ _ fun S _ => ?_
      calc
        ∑ i ∈ S, p i ≤ ∑ i : Fin (2 * m + 1), p i :=
          Finset.sum_le_univ_sum_of_nonneg hp.1
        _ = 1 := hp.2
    · have h1 := sum_le_kyFanNorm (k := 1) (r := p) (S := {hubCoord m}) (by simp)
      simpa [p] using h1
  have hconst : ∀ B ∈ sensitiveBlocks (hubCNF m) (hubRef m),
      γ * (∑ i ∈ B, p i) + (1 - γ) * trimSum 1 p B = γ := by
    intro B hBm
    rcases (mem_sensitiveBlocks_hubCNF_iff m B).mp hBm with ⟨j, hsub⟩
    have h0B : hubCoord m ∈ B := hsub (by simp [hubBlock])
    have hsumB : ∑ i ∈ B, p i = 1 := by simp [p, h0B]
    have htrimB : trimSum 1 p B = 0 := by
      apply le_antisymm
      · refine le_trans (trimSum_le_sum_sdiff (k := 1) (r := p) (B := B) (S := {hubCoord m})
          (Finset.singleton_subset_iff.mpr h0B) (by simp)) ?_
        have hzero : ∀ i ∈ B \ {hubCoord m}, p i = 0 := by
          intro i hi
          have hne : i ≠ hubCoord m := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_singleton.mpr h)
          simp [p, hne]
        rw [Finset.sum_eq_zero hzero]
      · unfold trimSum
        exact Finset.le_inf' _ _ fun S _ => Finset.sum_nonneg fun i _ => hp.1 i
    rw [hsumB, htrimB]; ring
  have hinf : (sensitiveBlocks (hubCNF m) (hubRef m)).inf' hB
      (fun B => γ * (∑ i ∈ B, p i) + (1 - γ) * trimSum 1 p B) = γ := by
    apply le_antisymm
    · obtain ⟨B, hBm⟩ := hB
      exact le_trans (Finset.inf'_le _ hBm) (le_of_eq (hconst B hBm))
    · exact Finset.le_inf' hB _ fun B hBm => le_of_eq (hconst B hBm).symm
  unfold fbsPrimalObj
  rw [hinf, hkf]; ring

/-- Exact upper bound for Naive Always-Trust (`r = p`) on Hub `f_m` at `k = 1`. -/
theorem hub_k1_naive_upper {m : ℕ} (hm : 1 ≤ m) {γ : ℝ} (_hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hB : (sensitiveBlocks (hubCNF m) (hubRef m)).Nonempty)
    (p : Fin (2 * m + 1) → ℝ) (hp : IsProbDist p) :
    fbsPrimalObj (sensitiveBlocks (hubCNF m) (hubRef m)) hB 1 γ p p ≤
      max ((1 + 2 * γ) / (2 * (m : ℝ) + 1)) (2 * γ - 1) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hnpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  set p0 : ℝ := p (hubCoord m)
  have hspSum : ∑ j : Fin m, (p (spokeL m j) + p (spokeR m j)) = 1 - p0 := by
    have h := hub_sum_coords m p
    rw [hp.2] at h; linarith
  have hp0_ge0 : 0 ≤ p0 := hp.1 (hubCoord m)
  have hp0_le1 : p0 ≤ 1 := by
    have hnn : 0 ≤ ∑ j : Fin m, (p (spokeL m j) + p (spokeR m j)) :=
      Finset.sum_nonneg fun j _ => add_nonneg (hp.1 _) (hp.1 _)
    linarith
  have hsumBlock : ∀ j : Fin m, ∑ i ∈ hubBlock m j, p i = p0 + p (spokeL m j) + p (spokeR m j) := by
    intro j
    have h1 : hubCoord m ∉ ({spokeL m j, spokeR m j} : Finset _) := by
      simp [hubCoord_ne_spokeL, hubCoord_ne_spokeR]
    have h2 : spokeL m j ≠ spokeR m j := spokeL_ne_spokeR m j j
    rw [hubBlock, Finset.sum_insert h1, Finset.sum_pair h2]; ring
  have havg : fbsPrimalObj (sensitiveBlocks (hubCNF m) (hubRef m)) hB 1 γ p p ≤
      γ * (p0 + (1 - p0) / (m : ℝ)) +
        (1 - γ) * ((∑ j : Fin m, trimSum 1 p (hubBlock m j)) / (m : ℝ)) -
        (1 - γ) * kyFanNorm 1 p := by
    unfold fbsPrimalObj
    have hinfLe : (m : ℝ) * (sensitiveBlocks (hubCNF m) (hubRef m)).inf' hB
        (fun B => γ * (∑ i ∈ B, p i) + (1 - γ) * trimSum 1 p B) ≤
        ∑ j : Fin m, (γ * (p0 + p (spokeL m j) + p (spokeR m j)) +
          (1 - γ) * trimSum 1 p (hubBlock m j)) := by
      calc
        (m : ℝ) * (sensitiveBlocks (hubCNF m) (hubRef m)).inf' hB
            (fun B => γ * (∑ i ∈ B, p i) + (1 - γ) * trimSum 1 p B)
            = ∑ _j : Fin m, (sensitiveBlocks (hubCNF m) (hubRef m)).inf' hB
                (fun B => γ * (∑ i ∈ B, p i) + (1 - γ) * trimSum 1 p B) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ ≤ ∑ j : Fin m, (γ * (∑ i ∈ hubBlock m j, p i) + (1 - γ) * trimSum 1 p (hubBlock m j)) :=
              Finset.sum_le_sum fun j _ => Finset.inf'_le _ (hubBlock_mem_sensitiveBlocks m j)
        _ = _ := Finset.sum_congr rfl fun j _ => by rw [hsumBlock j]
    have hsumRhs : ∑ j : Fin m, (γ * (p0 + p (spokeL m j) + p (spokeR m j)) +
          (1 - γ) * trimSum 1 p (hubBlock m j)) =
        (m : ℝ) * (γ * (p0 + (1 - p0) / (m : ℝ)) +
          (1 - γ) * ((∑ j : Fin m, trimSum 1 p (hubBlock m j)) / (m : ℝ))) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hs1 : ∑ j : Fin m, (p0 + p (spokeL m j) + p (spokeR m j)) = (m : ℝ) * p0 + (1 - p0) := by
        have : ∀ j : Fin m, p0 + p (spokeL m j) + p (spokeR m j) = p0 + (p (spokeL m j) + p (spokeR m j)) :=
          fun _ => by ring
        rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul, hspSum]
      rw [hs1]; field_simp [ne_of_gt hmpos]
    rw [hsumRhs] at hinfLe
    have hdiv := le_of_mul_le_mul_left hinfLe hmpos
    linarith
  by_cases hp0 : p0 ≤ 1 / (2 * (m : ℝ) + 1)
  · -- Small hub weight: trim by removing a spoke, bound kyFanNorm by average spoke
    have htrimSpoke : ∀ j : Fin m,
        trimSum 1 p (hubBlock m j) ≤ p0 + (p (spokeL m j) + p (spokeR m j)) / 2 := by
      intro j
      have hdropL : trimSum 1 p (hubBlock m j) ≤ p0 + p (spokeR m j) := by
        have hle := trimSum_le_sum_sdiff (k := 1) (r := p) (B := hubBlock m j) (S := {spokeL m j})
          (Finset.singleton_subset_iff.mpr (by simp [hubBlock])) (by simp)
        have hsdiff : hubBlock m j \ {spokeL m j} = {hubCoord m, spokeR m j} := by
          ext i
          simp only [Finset.mem_sdiff, mem_hubBlock_iff, Finset.mem_singleton, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | rfl | rfl, hne⟩
            · exact Or.inl rfl
            · exact absurd rfl hne
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, hubCoord_ne_spokeL m j⟩
            · exact ⟨Or.inr (Or.inr rfl), (spokeL_ne_spokeR m j j).symm⟩
        rw [hsdiff, Finset.sum_pair (hubCoord_ne_spokeR m j)] at hle
        exact hle
      have hdropR : trimSum 1 p (hubBlock m j) ≤ p0 + p (spokeL m j) := by
        have hle := trimSum_le_sum_sdiff (k := 1) (r := p) (B := hubBlock m j) (S := {spokeR m j})
          (Finset.singleton_subset_iff.mpr (by simp [hubBlock])) (by simp)
        have hsdiff : hubBlock m j \ {spokeR m j} = {hubCoord m, spokeL m j} := by
          ext i
          simp only [Finset.mem_sdiff, mem_hubBlock_iff, Finset.mem_singleton, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | rfl | rfl, hne⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd rfl hne
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, hubCoord_ne_spokeR m j⟩
            · exact ⟨Or.inr (Or.inl rfl), spokeL_ne_spokeR m j j⟩
        rw [hsdiff, Finset.sum_pair (hubCoord_ne_spokeL m j)] at hle
        exact hle
      linarith
    have hsumTrim : (∑ j : Fin m, trimSum 1 p (hubBlock m j)) / (m : ℝ) ≤
        p0 + (1 - p0) / (2 * (m : ℝ)) := by
      have hs : ∑ j : Fin m, trimSum 1 p (hubBlock m j) ≤ (m : ℝ) * p0 + (1 - p0) / 2 := by
        calc
          ∑ j : Fin m, trimSum 1 p (hubBlock m j)
              ≤ ∑ j : Fin m, (p0 + (p (spokeL m j) + p (spokeR m j)) / 2) :=
                Finset.sum_le_sum fun j _ => htrimSpoke j
          _ = (m : ℝ) * p0 + (1 - p0) / 2 := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
                  ← Finset.sum_div, hspSum]
      rw [div_le_iff₀ hmpos]
      have : (p0 + (1 - p0) / (2 * (m : ℝ))) * (m : ℝ) = (m : ℝ) * p0 + (1 - p0) / 2 := by
        field_simp [ne_of_gt hmpos]
      linarith
    have hkfGe : (1 - p0) / (2 * (m : ℝ)) ≤ kyFanNorm 1 p := by
      rw [div_le_iff₀ (by positivity)]
      calc
        1 - p0 = ∑ j : Fin m, (p (spokeL m j) + p (spokeR m j)) := hspSum.symm
        _ ≤ ∑ _j : Fin m, (kyFanNorm 1 p + kyFanNorm 1 p) := by
              refine Finset.sum_le_sum fun j _ => add_le_add ?_ ?_
              · simpa using sum_le_kyFanNorm (k := 1) (r := p) (S := {spokeL m j}) (by simp)
              · simpa using sum_le_kyFanNorm (k := 1) (r := p) (S := {spokeR m j}) (by simp)
        _ = kyFanNorm 1 p * (2 * (m : ℝ)) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    have hstep1 := mul_le_mul_of_nonneg_left hsumTrim h1γ
    have hstep2 := mul_le_mul_of_nonneg_left hkfGe h1γ
    have hmono : p0 + γ * ((1 - p0) / (m : ℝ)) ≤ (1 + 2 * γ) / (2 * (m : ℝ) + 1) := by
      have hcoef : 0 ≤ 1 - γ / (m : ℝ) := by
        have : γ / (m : ℝ) ≤ 1 := by rw [div_le_one hmpos]; linarith
        linarith
      have hmul := mul_le_mul_of_nonneg_left hp0 hcoef
      have hrew1 : p0 + γ * ((1 - p0) / (m : ℝ)) = (1 - γ / (m : ℝ)) * p0 + γ / (m : ℝ) := by ring
      have hrew2 : (1 - γ / (m : ℝ)) * (1 / (2 * (m : ℝ) + 1)) + γ / (m : ℝ) =
          (1 + 2 * γ) / (2 * (m : ℝ) + 1) := by
        field_simp [ne_of_gt hmpos, ne_of_gt hnpos]; ring
      linarith
    refine le_trans ?_ (le_max_left _ _)
    linarith
  · -- Large hub weight: trim by removing hub, kyFanNorm ≥ p0, convex combination of endpoints
    have hp0gt : 1 / (2 * (m : ℝ) + 1) < p0 := lt_of_not_ge hp0
    have htrimHub : ∀ j : Fin m, trimSum 1 p (hubBlock m j) ≤ p (spokeL m j) + p (spokeR m j) := by
      intro j
      have hle := trimSum_le_sum_sdiff (k := 1) (r := p) (B := hubBlock m j) (S := {hubCoord m})
        (Finset.singleton_subset_iff.mpr (by simp [hubBlock])) (by simp)
      have hsdiff : hubBlock m j \ {hubCoord m} = {spokeL m j, spokeR m j} := by
        ext i
        simp only [Finset.mem_sdiff, mem_hubBlock_iff, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | rfl | rfl, hne⟩
          · exact absurd rfl hne
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), (hubCoord_ne_spokeL m j).symm⟩
          · exact ⟨Or.inr (Or.inr rfl), (hubCoord_ne_spokeR m j).symm⟩
      rw [hsdiff, Finset.sum_pair (spokeL_ne_spokeR m j j)] at hle
      exact hle
    have hsumTrim : (∑ j : Fin m, trimSum 1 p (hubBlock m j)) / (m : ℝ) ≤ (1 - p0) / (m : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hmpos)
      calc
        ∑ j : Fin m, trimSum 1 p (hubBlock m j)
            ≤ ∑ j : Fin m, (p (spokeL m j) + p (spokeR m j)) :=
              Finset.sum_le_sum fun j _ => htrimHub j
        _ = 1 - p0 := hspSum
    have hkfGe : p0 ≤ kyFanNorm 1 p := by
      simpa [p0] using sum_le_kyFanNorm (k := 1) (r := p) (S := {hubCoord m}) (by simp)
    have hstep1 := mul_le_mul_of_nonneg_left hsumTrim h1γ
    have hstep2 := mul_le_mul_of_nonneg_left hkfGe h1γ
    set vN : ℝ := max ((1 + 2 * γ) / (2 * (m : ℝ) + 1)) (2 * γ - 1)
    set lam : ℝ := ((2 * (m : ℝ) + 1) * p0 - 1) / (2 * (m : ℝ))
    have hlam0 : 0 ≤ lam := by
      apply div_nonneg _ (by positivity)
      have := (div_lt_iff₀ hnpos).mp hp0gt
      linarith
    have hlam1 : lam ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have hconv : (2 * γ - 1) * p0 + (1 - p0) / (m : ℝ) =
        (1 - lam) * ((1 + 2 * γ) / (2 * (m : ℝ) + 1)) + lam * (2 * γ - 1) := by
      dsimp [lam]; field_simp [ne_of_gt hmpos, ne_of_gt hnpos]; ring
    have hcvLe : (1 - lam) * ((1 + 2 * γ) / (2 * (m : ℝ) + 1)) + lam * (2 * γ - 1) ≤ vN := by
      have h1 := mul_le_mul_of_nonneg_left (le_max_left ((1 + 2 * γ) / (2 * (m : ℝ) + 1)) (2 * γ - 1))
        (sub_nonneg.mpr hlam1)
      have h2 := mul_le_mul_of_nonneg_left (le_max_right ((1 + 2 * γ) / (2 * (m : ℝ) + 1)) (2 * γ - 1))
        hlam0
      dsimp [vN]; linarith
    have hcomb : γ * (p0 + (1 - p0) / (m : ℝ)) + (1 - γ) * ((1 - p0) / (m : ℝ)) - (1 - γ) * p0 =
        (2 * γ - 1) * p0 + (1 - p0) / (m : ℝ) := by ring
    linarith

/-! ### 4. Adaptive Multi-Query PVG Lower Bound `≤ min(1, q / m)` & `MainTheorem1Spec (1c)` -/

lemma oracleTree_accProb_bounds {n : ℕ} (T : OracleTree n) (hV : T.Valid)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (x : BitVecN n) (S : Finset (Fin n)) :
    0 ≤ T.accProb γ x S ∧ T.accProb γ x S ≤ 1 := by
  induction T with
  | mk op k ih =>
    cases op with
    | leaf p => exact hV
    | query i =>
      simp only [OracleTree.accProb]
      have h1 := ih (true, x i) (hV (true, x i))
      have h2 := ih (false, xorSet x S i) (hV (false, xorSet x S i))
      have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
      exact ⟨add_nonneg (mul_nonneg hγ0 h1.1) (mul_nonneg h1γ h2.1), by nlinarith⟩
    | chance m w =>
      simp only [OracleTree.accProb]
      rcases hV with ⟨hw0, hwsum, hkV⟩
      refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (hw0 j) (ih j (hkV j)).1, ?_⟩
      calc
        ∑ j : Fin m, w j * OracleTree.accProb γ x S (k j) ≤ ∑ j : Fin m, w j * 1 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j (hkV j)).2 (hw0 j)
        _ = 1 := by simp [hwsum]

lemma xorSet_empty {n : ℕ} (x : BitVecN n) : xorSet x ∅ = x := by
  funext i; simp [xorSet]

/-- Universal 1-bit-flip sensitivity bound for adaptive `OracleTree` at `γ = 0`. -/
theorem oracleTree_sum_accProb_zero_sub_le_depth {n : ℕ} (T : OracleTree n) (hV : T.Valid) :
    ∀ (y : BitVecN n) (I : Finset (Fin n)),
      ∑ i ∈ I, (T.accProb 0 y ∅ - T.accProb 0 (xorSet y {i}) ∅) ≤ (T.queryDepth : ℝ) := by
  induction T with
  | mk op k ih =>
    intro y I
    cases op with
    | leaf p =>
      simp [OracleTree.accProb, OracleTree.queryDepth]
    | chance m w =>
      rcases hV with ⟨hw0, hwsum, hkV⟩
      simp only [OracleTree.accProb]
      have hrew : ∑ i ∈ I, ((∑ j : Fin m, w j * OracleTree.accProb 0 y ∅ (k j)) -
            (∑ j : Fin m, w j * OracleTree.accProb 0 (xorSet y {i}) ∅ (k j))) =
          ∑ j : Fin m, w j * ∑ i ∈ I,
            (OracleTree.accProb 0 y ∅ (k j) - OracleTree.accProb 0 (xorSet y {i}) ∅ (k j)) := by
        calc
          ∑ i ∈ I, ((∑ j : Fin m, w j * OracleTree.accProb 0 y ∅ (k j)) -
              (∑ j : Fin m, w j * OracleTree.accProb 0 (xorSet y {i}) ∅ (k j)))
              = ∑ i ∈ I, ∑ j : Fin m, w j *
                  (OracleTree.accProb 0 y ∅ (k j) - OracleTree.accProb 0 (xorSet y {i}) ∅ (k j)) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun j _ => (mul_sub _ _ _).symm
          _ = ∑ j : Fin m, ∑ i ∈ I, w j *
                (OracleTree.accProb 0 y ∅ (k j) - OracleTree.accProb 0 (xorSet y {i}) ∅ (k j)) :=
                Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      rw [hrew]
      have hsup : ∀ j : Fin m, (OracleTree.queryDepth (k j) : ℝ) ≤
          (OracleTree.queryDepth (⟨OracleOp.chance m w, k⟩ : OracleTree n) : ℝ) := by
        intro j
        exact_mod_cast Finset.le_sup (f := fun j' : Fin m => OracleTree.queryDepth (k j'))
          (Finset.mem_univ j)
      calc
        ∑ j : Fin m, w j * ∑ i ∈ I,
            (OracleTree.accProb 0 y ∅ (k j) - OracleTree.accProb 0 (xorSet y {i}) ∅ (k j))
            ≤ ∑ j : Fin m, w j *
                (OracleTree.queryDepth (⟨OracleOp.chance m w, k⟩ : OracleTree n) : ℝ) :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (le_trans (ih j (hkV j) y I) (hsup j)) (hw0 j)
        _ = (OracleTree.queryDepth (⟨OracleOp.chance m w, k⟩ : OracleTree n) : ℝ) := by
              rw [← Finset.sum_mul, hwsum, one_mul]
    | query idx =>
      have hdepGe : 1 + OracleTree.queryDepth (k (false, y idx)) ≤
          OracleTree.queryDepth (⟨OracleOp.query idx, k⟩ : OracleTree n) := by
        simp only [OracleTree.queryDepth]
        cases hy : y idx <;> omega
      have hdepR : (1 : ℝ) + (OracleTree.queryDepth (k (false, y idx)) : ℝ) ≤
          (OracleTree.queryDepth (⟨OracleOp.query idx, k⟩ : OracleTree n) : ℝ) := by exact_mod_cast hdepGe
      have hneEq : ∀ i : Fin n, i ≠ idx →
          OracleTree.accProb 0 (xorSet y {i}) ∅ (⟨OracleOp.query idx, k⟩ : OracleTree n) =
          OracleTree.accProb 0 (xorSet y {i}) ∅ (k (false, y idx)) := by
        intro i hi
        simp only [OracleTree.accProb, zero_mul, zero_add, sub_zero, one_mul, xorSet_empty]
        have hxi : xorSet y {i} idx = y idx := by simp [xorSet, hi.symm]
        rw [hxi]
      have hyEq : OracleTree.accProb 0 y ∅ (⟨OracleOp.query idx, k⟩ : OracleTree n) =
          OracleTree.accProb 0 y ∅ (k (false, y idx)) := by
        simp only [OracleTree.accProb, zero_mul, zero_add, sub_zero, one_mul, xorSet_empty]
      by_cases hidx : idx ∈ I
      · rw [← Finset.add_sum_erase I _ hidx]
        have h1 : OracleTree.accProb 0 y ∅ (⟨OracleOp.query idx, k⟩ : OracleTree n) -
            OracleTree.accProb 0 (xorSet y {idx}) ∅ (⟨OracleOp.query idx, k⟩ : OracleTree n) ≤ 1 := by
          have hb1 := oracleTree_accProb_bounds ⟨OracleOp.query idx, k⟩ hV le_rfl zero_le_one y ∅
          have hb2 := oracleTree_accProb_bounds ⟨OracleOp.query idx, k⟩ hV le_rfl zero_le_one
            (xorSet y {idx}) ∅
          linarith
        have hrest : ∑ i ∈ I.erase idx,
            (OracleTree.accProb 0 y ∅ (⟨OracleOp.query idx, k⟩ : OracleTree n) -
              OracleTree.accProb 0 (xorSet y {i}) ∅ (⟨OracleOp.query idx, k⟩ : OracleTree n)) =
            ∑ i ∈ I.erase idx,
              (OracleTree.accProb 0 y ∅ (k (false, y idx)) -
                OracleTree.accProb 0 (xorSet y {i}) ∅ (k (false, y idx))) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hyEq, hneEq i (Finset.mem_erase.mp hi).1]
        have h2 := ih (false, y idx) (hV (false, y idx)) y (I.erase idx)
        linarith
      · have hall : ∑ i ∈ I,
            (OracleTree.accProb 0 y ∅ (⟨OracleOp.query idx, k⟩ : OracleTree n) -
              OracleTree.accProb 0 (xorSet y {i}) ∅ (⟨OracleOp.query idx, k⟩ : OracleTree n)) =
            ∑ i ∈ I,
              (OracleTree.accProb 0 y ∅ (k (false, y idx)) -
                OracleTree.accProb 0 (xorSet y {i}) ∅ (k (false, y idx))) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ idx := fun h => hidx (h ▸ hi)
          rw [hyEq, hneEq i hne]
        have h2 := ih (false, y idx) (hV (false, y idx)) y I
        linarith

/-- Adaptive multi-query PVG lower bound on Hub `f_m`: `Δ ≤ min(1, q / m)`. -/
theorem hub_adaptive_pvg_lower_bound {m q : ℕ} (hm : 1 ≤ m)
    (T : OracleTree (2 * m + 1)) (Δ : ℝ) (hV : T.Valid) (hdep : T.queryDepth ≤ q)
    (hgap : PVGAchievesGap (instancePromise (hubCNF m) (hubRef m)) 1 0 T Δ) :
    Δ ≤ min 1 ((q : ℝ) / (m : ℝ)) := by
  obtain ⟨c, s, hcomp, hsound, hcs⟩ := hgap
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  apply le_min
  · have hc := hcomp (hubRef m) (Finset.mem_singleton_self _) ∅ (by simp)
    have hu0 : xorSet (hubRef m) (hubBlock m ⟨0, hm⟩) ∈ (instancePromise (hubCNF m) (hubRef m)).D0 := by
      simp only [instancePromise, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.mem_filter.mp (hubBlock_mem_sensitiveBlocks m ⟨0, hm⟩)).2
    have hs := hsound _ hu0 ∅ (by simp)
    have hb1 := oracleTree_accProb_bounds T hV le_rfl zero_le_one (hubRef m) ∅
    have hb2 := oracleTree_accProb_bounds T hV le_rfl zero_le_one
      (xorSet (hubRef m) (hubBlock m ⟨0, hm⟩)) ∅
    linarith
  · rw [le_div_iff₀ hmpos]
    let y : BitVecN (2 * m + 1) := xorSet (hubRef m) {hubCoord m}
    have hYeq : T.accProb 0 (hubRef m) {hubCoord m} = T.accProb 0 y ∅ :=
      oracleTree_accProb_zero_eq_of_xorSet_eq T (by rw [xorSet_empty])
    have hNeq : ∀ j : Fin m,
        T.accProb 0 (xorSet (hubRef m) (hubBlock m j)) {spokeL m j} =
        T.accProb 0 (xorSet y {spokeR m j}) ∅ := by
      intro j
      refine oracleTree_accProb_zero_eq_of_xorSet_eq T ?_
      rw [xorSet_empty]
      funext i
      dsimp [y]
      unfold xorSet
      by_cases h0 : i = hubCoord m
      · subst h0
        simp [hubBlock, hubCoord_ne_spokeL, hubCoord_ne_spokeR]
      · by_cases hL : i = spokeL m j
        · subst hL
          simp [hubBlock, (hubCoord_ne_spokeL m j).symm, spokeL_ne_spokeR]
        · by_cases hR : i = spokeR m j
          · subst hR
            simp [hubBlock, (hubCoord_ne_spokeR m j).symm, (spokeL_ne_spokeR m j j).symm]
          · simp [mem_hubBlock_iff, h0, hL, hR]
    have hstep : ∀ j : Fin m, Δ ≤ T.accProb 0 y ∅ - T.accProb 0 (xorSet y {spokeR m j}) ∅ := by
      intro j
      have hc := hcomp (hubRef m) (Finset.mem_singleton_self _) {hubCoord m} (by simp)
      have hu : xorSet (hubRef m) (hubBlock m j) ∈ (instancePromise (hubCNF m) (hubRef m)).D0 := by
        simp only [instancePromise, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (Finset.mem_filter.mp (hubBlock_mem_sensitiveBlocks m j)).2
      have hs := hsound _ hu {spokeL m j} (by simp)
      rw [hYeq] at hc
      rw [hNeq j] at hs
      linarith
    have hsum : Δ * (m : ℝ) ≤
        ∑ i ∈ Finset.univ.image (spokeR m), (T.accProb 0 y ∅ - T.accProb 0 (xorSet y {i}) ∅) := by
      rw [Finset.sum_image (fun a _ b _ h => spokeR_injective m h)]
      calc
        Δ * (m : ℝ) = ∑ _j : Fin m, Δ := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ j : Fin m, (T.accProb 0 y ∅ - T.accProb 0 (xorSet y {spokeR m j}) ∅) :=
          Finset.sum_le_sum fun j _ => hstep j
    have hbd := oracleTree_sum_accProb_zero_sub_le_depth T hV y (Finset.univ.image (spokeR m))
    have hqR : (T.queryDepth : ℝ) ≤ (q : ℝ) := by exact_mod_cast hdep
    linarith

/-- Complete `MainTheorem1Spec (1c)` assembly for Hub `f_m` separation, VoSA, VoD & adaptive PVG bound. -/
theorem main_thm_1c_hub :
    (∀ (m : ℕ) (γ : ℝ), 1 ≤ m → 0 ≤ γ → γ ≤ 1 →
      let z : BitVecN (2 * m + 1) := fun _ => true
      let P := instancePromise (hubCNF m) z
      let vOpt := max ((1 + 2 * γ) / (2 * (m : ℝ) + 1)) γ
      let vNaive := max ((1 + 2 * γ) / (2 * (m : ℝ) + 1)) (2 * γ - 1)
      let vDeb := (1 + 2 * γ) / 3
      (∃ T : OracleTree (2 * m + 1), T.Valid ∧ T.queryDepth ≤ 1 ∧ PVGAchievesGap P 0 γ T 1) ∧
      (∀ (T : OracleTree (2 * m + 1)) (Δ : ℝ), T.Valid → T.queryDepth ≤ 1 →
        PVGAchievesGap P 1 γ T Δ → Δ ≤ vOpt) ∧
      (∃ T : OracleTree (2 * m + 1), T.Valid ∧ T.queryDepth ≤ 1 ∧ PVGAchievesGap P 1 γ T vOpt) ∧
      (∀ hB : (sensitiveBlocks (hubCNF m) z).Nonempty,
        (∀ p : Fin (2 * m + 1) → ℝ, IsProbDist p →
          fbsPrimalObj (sensitiveBlocks (hubCNF m) z) hB 1 γ p p ≤ vNaive) ∧
        (∃ p : Fin (2 * m + 1) → ℝ, IsProbDist p ∧
          fbsPrimalObj (sensitiveBlocks (hubCNF m) z) hB 1 γ p p = vNaive)) ∧
      (∃ prot : DebateProtocol (2 * m + 1) (BitVecN (2 * m + 1)) 1,
        prot.Valid P 1 ∧ DebateAchievesGap P 1 γ prot vDeb) ∧
      (γ = 1 / 2 → (m = 1 → vOpt / vNaive = 1) ∧ (2 ≤ m → vOpt / vNaive = (2 * (m : ℝ) + 1) / 4)) ∧
      (γ = 0 → vDeb / vOpt = (2 * (m : ℝ) + 1) / 3)) ∧
    (∀ (m q : ℕ) (T : OracleTree (2 * m + 1)) (Δ : ℝ),
      1 ≤ m → T.Valid → T.queryDepth ≤ q →
      PVGAchievesGap (instancePromise (hubCNF m) (fun _ => true)) 1 0 T Δ →
      Δ ≤ min 1 ((q : ℝ) / (m : ℝ))) := by
  refine ⟨?_, fun m q T Δ hm hV hdep hgap => hub_adaptive_pvg_lower_bound hm T Δ hV hdep hgap⟩
  intro m γ hm hγ0 hγ1
  have hB : (sensitiveBlocks (hubCNF m) (hubRef m)).Nonempty := sensitiveBlocks_hubCNF_nonempty hm
  have hnpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  refine ⟨hub_k0_pvg_gap_one hm hγ0 hγ1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T Δ hV hdep hgap
    obtain ⟨p', r', hpr', hle⟩ := pvg_1query_le_fbs (Nat.zero_lt_succ (2 * m)) (hubCNF m)
      (hubRef m) hB γ hγ0 hγ1 T hV hdep Δ hgap
    exact le_trans hle (hub_k1_fbs_upper hm hγ0 hγ1 hB p' r' hpr')
  · by_cases hle : (1 + 2 * γ) / (2 * (m : ℝ) + 1) ≤ γ
    · have hmaxEq : max ((1 + 2 * γ) / (2 * (m : ℝ) + 1)) γ = γ := max_eq_right hle
      obtain ⟨hpr, hEq⟩ := hub_abstain_fbsPrimalObj (γ := γ) hB
      obtain ⟨hV, hdep, hgap⟩ := pvg_1query_realize (hubCNF m) (hubRef m) hB γ hγ0 hγ1 _ _ hpr
      exact ⟨_, hV, hdep, pvgAchievesGap_mono (by linarith) hgap⟩
    · have hmaxEq : max ((1 + 2 * γ) / (2 * (m : ℝ) + 1)) γ = (1 + 2 * γ) / (2 * (m : ℝ) + 1) :=
        max_eq_left (le_of_not_ge hle)
      obtain ⟨hpr, hEq⟩ := hub_uniform_fbsPrimalObj hm hγ0 hγ1 hB
      obtain ⟨hV, hdep, hgap⟩ := pvg_1query_realize (hubCNF m) (hubRef m) hB γ hγ0 hγ1 _ _ hpr
      exact ⟨_, hV, hdep, pvgAchievesGap_mono (by linarith) hgap⟩
  · intro hB'
    refine ⟨fun p hp => hub_k1_naive_upper hm hγ0 hγ1 hB' p hp, ?_⟩
    by_cases hle : (1 + 2 * γ) / (2 * (m : ℝ) + 1) ≤ 2 * γ - 1
    · rw [max_eq_right hle]
      obtain ⟨hp, hEq⟩ := hub_delta0_fbsPrimalObj (γ := γ) hB'
      exact ⟨_, hp, hEq⟩
    · rw [max_eq_left (le_of_not_ge hle)]
      obtain ⟨hpr, hEq⟩ := hub_uniform_fbsPrimalObj hm hγ0 hγ1 hB'
      exact ⟨_, hpr.1, hEq⟩
  · obtain ⟨hPV, hgap⟩ := debate_1query_lower (k := 1) (d := 3)
      (instancePromise (hubCNF m) (hubRef m)) γ
      (hub_instancePromise_valid hm) (by omega) (hub_instancePromise_exactSep hm).1 hγ0 hγ1
    have hmax : max γ (1 - (1 - γ) * (2 * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ))) = (1 + 2 * γ) / 3 := by
      have h1 : 1 - (1 - γ) * (2 * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = (1 + 2 * γ) / 3 := by norm_num; ring
      rw [h1, max_eq_right (by linarith)]
    rw [hmax] at hgap
    exact ⟨debate1QueryProt (instancePromise (hubCNF m) (hubRef m)) 1, hPV, hgap⟩
  · intro hγ
    subst hγ
    refine ⟨fun hm1 => ?_, fun hm2 => ?_⟩
    · subst hm1; norm_num
    · have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      have h1 : (1 + 2 * (1 / 2 : ℝ)) / (2 * (m : ℝ) + 1) ≤ (1 / 2 : ℝ) := by
        rw [div_le_iff₀ hnpos]; linarith
      have h2 : (2 * (1 / 2 : ℝ) - 1) ≤ (1 + 2 * (1 / 2 : ℝ)) / (2 * (m : ℝ) + 1) := by
        have : (0 : ℝ) ≤ (1 + 2 * (1 / 2 : ℝ)) / (2 * (m : ℝ) + 1) := by positivity
        linarith
      rw [max_eq_right h1, max_eq_left h2]
      field_simp [ne_of_gt hnpos]; ring
  · intro hγ
    subst hγ
    have h1 : (0 : ℝ) ≤ (1 + 2 * (0 : ℝ)) / (2 * (m : ℝ) + 1) := by positivity
    rw [max_eq_left h1]
    field_simp [ne_of_gt hnpos]

end FaultTolerantOversight
