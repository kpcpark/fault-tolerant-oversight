module

public import FaultTolerantOversight.Statement
public import FaultTolerantOversight.MinimaxCore
public import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic

/-!
# Fault-Tolerant Scalable Oversight (`FT-OVERSIGHT`)
## Module 6: Hypergeometric Condorcet Law & Universal Breadth Optimality (`FaultTolerantOversight/CondorcetBreadth.lean`)

Establishes `MainTheorem3Spec (3a)`:
1. Ky-Fan worst-case 0-error allocation law `2 ‖a‖_(k) ≤ q - 1` and pure-breadth uniqueness
   at the minimal budget `q = 2k + 1`.
2. Strictly guarded Hypergeometric Parity Plateau (`errBreadth d k (2r) = errBreadth d k (2r - 1)`)
   and exact Condorcet Step identity via a unified 1-step without-replacement difference lemma.
3. Binomial-unimodality likelihood-ratio inequality for `2k < d`.
4. Universal breadth optimality over all judge-unaware adaptive randomized `R`-round Debate
   protocols of query depth `≤ q`, attained by 1-round Pure Breadth + `EOM`, together with
   strict breadth dominance for odd `3 ≤ q ≤ 2k + 1` and parity-plateau breaking for `γ ∈ (0, 1)`.
-/

@[expose] public section

namespace FaultTolerantOversight

open Finset

/-! ### 1. Ky-Fan 0-Error Allocation Law & Pure Breadth Uniqueness (`MainTheorem3Spec (3a-1)`) -/

/-- Worst-case 0-error under unweighted majority on non-adaptive allocation `a` (`∑ a = q`)
    holds iff `2 ‖a‖_(k) ≤ q - 1`, and at `q = 2k + 1 ≤ d` holds iff `a_i ≤ 1` for all `i`. -/
theorem allocation_zero_error_kyFan_and_breadth (d k q : ℕ) (a : Fin d → ℕ)
    (_hq : 1 ≤ q) (hsum : ∑ i : Fin d, a i = q) :
    ((∀ S : Finset (Fin d), S.card ≤ k → 2 * (∑ i ∈ S, a i) < q) ↔
      2 * kyFanNorm k (fun i => (a i : ℝ)) ≤ (q : ℝ) - 1) ∧
    (q = 2 * k + 1 → 2 * k + 1 ≤ d →
      ((∀ S : Finset (Fin d), S.card ≤ k → 2 * (∑ i ∈ S, a i) < q) ↔ ∀ i : Fin d, a i ≤ 1)) := by
  constructor
  · constructor
    · intro hall
      unfold kyFanNorm
      have hsup : (powersetLe k (Finset.univ : Finset (Fin d))).sup'
          (powersetLe_nonempty k Finset.univ) (fun S => ∑ i ∈ S, (a i : ℝ)) ≤ ((q : ℝ) - 1) / 2 := by
        refine Finset.sup'_le _ _ fun S hS => ?_
        have hlt : 2 * (∑ i ∈ S, a i) < q := hall S (mem_powersetLe.mp hS).2
        have hleN : 2 * (∑ i ∈ S, a i) + 1 ≤ q := hlt
        have hleR : 2 * (∑ i ∈ S, (a i : ℝ)) + 1 ≤ (q : ℝ) := by exact_mod_cast hleN
        linarith
      linarith
    · intro hkf S hSc
      have hle : ∑ i ∈ S, (a i : ℝ) ≤ kyFanNorm k (fun i => (a i : ℝ)) :=
        sum_le_kyFanNorm (r := fun i => (a i : ℝ)) hSc
      have hltR : ((2 * (∑ i ∈ S, a i) : ℕ) : ℝ) < (q : ℝ) := by
        push_cast; linarith
      exact_mod_cast hltR
  · intro hqeq _hd
    constructor
    · intro hall i0
      by_contra hgt
      have hi0 : 2 ≤ a i0 := by omega
      cases k with
      | zero =>
        have hle : a i0 ≤ ∑ i : Fin d, a i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
        omega
      | succ k' =>
        let U' : Finset (Fin d) := (Finset.univ.erase i0).filter (fun i => 1 ≤ a i)
        have hi0notU : i0 ∉ U' := by simp [U']
        by_cases hU : U'.card ≤ k'
        · let S : Finset (Fin d) := insert i0 U'
          have hSc : S.card ≤ k' + 1 := by
            rw [Finset.card_insert_of_notMem hi0notU]; omega
          have hsub : ∑ i ∈ S, a i = ∑ i : Fin d, a i := by
            refine Finset.sum_subset (Finset.subset_univ S) ?_
            intro j _ hjS
            have hne : j ≠ i0 := fun h => hjS (h ▸ Finset.mem_insert_self i0 U')
            have hjnotU : j ∉ U' := fun h => hjS (Finset.mem_insert_of_mem h)
            have hnotge : ¬ (1 ≤ a j) := by
              intro h1
              exact hjnotU (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩, h1⟩)
            omega
          have hbad := hall S hSc
          rw [hsub, hsum] at hbad
          omega
        · have hge : k' ≤ U'.card := by omega
          obtain ⟨T, hTU, hTc⟩ := Finset.exists_subset_card_eq hge
          have hi0notT : i0 ∉ T := fun h => hi0notU (hTU h)
          let S : Finset (Fin d) := insert i0 T
          have hSc : S.card ≤ k' + 1 := by
            rw [Finset.card_insert_of_notMem hi0notT, hTc]
          have hTsum : k' ≤ ∑ i ∈ T, a i := by
            calc
              k' = ∑ _i ∈ T, (1 : ℕ) := by simp [hTc]
              _ ≤ ∑ i ∈ T, a i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp (hTU hi)).2
          have hSsum : k' + 2 ≤ ∑ i ∈ S, a i := by
            rw [Finset.sum_insert hi0notT]; omega
          have hbad := hall S hSc
          omega
    · intro hle1 S hSc
      have hSsum : ∑ i ∈ S, a i ≤ k := by
        calc
          ∑ i ∈ S, a i ≤ ∑ _i ∈ S, (1 : ℕ) := Finset.sum_le_sum fun i _ => hle1 i
          _ = S.card := by simp
          _ ≤ k := hSc
      omega

/-! ### 2. Hypergeometric 1-Step Difference, Parity Plateau & Condorcet Step (`3a-2`, `3a-3`) -/

/-- Majority tie-broken indicator weight used in `errBreadth d k q`. -/
noncomputable def condorcetWeight (q x : ℕ) : ℝ :=
  if q < 2 * x then 1 else if 2 * x = q then 1 / 2 else 0

lemma errBreadth_eq_sum_weight (d k q : ℕ) :
    errBreadth d k q =
      (∑ x ∈ Finset.range (q + 1),
        ((Nat.choose k x * Nat.choose (d - k) (q - x) : ℕ) : ℝ) * condorcetWeight q x) /
      (Nat.choose d q : ℝ) := rfl

lemma nat_sub_mul_choose_eq (n x : ℕ) :
    (n - x) * Nat.choose n x = (x + 1) * Nat.choose n (x + 1) := by
  by_cases hx : x < n
  · have h := Nat.choose_succ_right_eq n x
    have hmul : Nat.choose n (x + 1) * (x + 1) = Nat.choose n x * (n - x) := by
      simpa [Nat.mul_comm] using h
    linarith
  · have h1 : n - x = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hx)
    have h2 : Nat.choose n (x + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

lemma choose_mul_step_eq (d q : ℕ) :
    (d - q) * Nat.choose d q = (q + 1) * Nat.choose d (q + 1) :=
  nat_sub_mul_choose_eq d q

/-- Exact 1-step without-replacement hypergeometric transition identity. -/
lemma hypergeom_step_weighted_sum (d k q : ℕ) (f : ℕ → ℝ) :
    ((q + 1 : ℕ) : ℝ) * ∑ y ∈ Finset.range (q + 2),
      ((Nat.choose k y * Nat.choose (d - k) (q + 1 - y) : ℕ) : ℝ) * f y =
    ∑ x ∈ Finset.range (q + 1),
      ((Nat.choose k x * Nat.choose (d - k) (q - x) : ℕ) : ℝ) *
        (((k - x : ℕ) : ℝ) * f (x + 1) + ((d - k - (q - x) : ℕ) : ℝ) * f x) := by
  have h1 : ∑ x ∈ Finset.range (q + 1),
      ((Nat.choose k x * Nat.choose (d - k) (q - x) : ℕ) : ℝ) * (((k - x : ℕ) : ℝ) * f (x + 1)) =
      ∑ y ∈ Finset.range (q + 2),
        (y : ℝ) * ((Nat.choose k y * Nat.choose (d - k) (q + 1 - y) : ℕ) : ℝ) * f y := by
    symm
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsub : q + 1 - (x + 1) = q - x := by omega
    have hch : (((k - x) * Nat.choose k x : ℕ) : ℝ) = (((x + 1) * Nat.choose k (x + 1) : ℕ) : ℝ) := by
      exact_mod_cast nat_sub_mul_choose_eq k x
    rw [hsub]
    push_cast at hch ⊢
    calc
      ((x : ℝ) + 1) * ((Nat.choose k (x + 1) : ℝ) * (Nat.choose (d - k) (q - x) : ℝ)) * f (x + 1)
          = (((x : ℝ) + 1) * (Nat.choose k (x + 1) : ℝ)) * (Nat.choose (d - k) (q - x) : ℝ) * f (x + 1) := by ring
      _ = (((k - x : ℕ) : ℝ) * (Nat.choose k x : ℝ)) * (Nat.choose (d - k) (q - x) : ℝ) * f (x + 1) := by rw [← hch]
      _ = _ := by ring
  have h2 : ∑ x ∈ Finset.range (q + 1),
      ((Nat.choose k x * Nat.choose (d - k) (q - x) : ℕ) : ℝ) * (((d - k - (q - x) : ℕ) : ℝ) * f x) =
      ∑ y ∈ Finset.range (q + 2),
        ((q + 1 - y : ℕ) : ℝ) * ((Nat.choose k y * Nat.choose (d - k) (q + 1 - y) : ℕ) : ℝ) * f y := by
    symm
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxle : x ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    have hsucc : q + 1 - x = (q - x) + 1 := by omega
    have hch : (((d - k - (q - x)) * Nat.choose (d - k) (q - x) : ℕ) : ℝ) =
        ((((q - x) + 1) * Nat.choose (d - k) ((q - x) + 1) : ℕ) : ℝ) := by
      exact_mod_cast nat_sub_mul_choose_eq (d - k) (q - x)
    rw [hsucc]
    push_cast at hch ⊢
    calc
      (((q - x : ℕ) : ℝ) + 1) * ((Nat.choose k x : ℝ) * (Nat.choose (d - k) ((q - x) + 1) : ℝ)) * f x
          = (Nat.choose k x : ℝ) * ((((q - x : ℕ) : ℝ) + 1) * (Nat.choose (d - k) ((q - x) + 1) : ℝ)) * f x := by ring
      _ = (Nat.choose k x : ℝ) * (((d - k - (q - x) : ℕ) : ℝ) * (Nat.choose (d - k) (q - x) : ℝ)) * f x := by rw [← hch]
      _ = _ := by ring
  have hsplit : ∑ x ∈ Finset.range (q + 1),
      ((Nat.choose k x * Nat.choose (d - k) (q - x) : ℕ) : ℝ) *
        (((k - x : ℕ) : ℝ) * f (x + 1) + ((d - k - (q - x) : ℕ) : ℝ) * f x) =
      (∑ x ∈ Finset.range (q + 1),
        ((Nat.choose k x * Nat.choose (d - k) (q - x) : ℕ) : ℝ) * (((k - x : ℕ) : ℝ) * f (x + 1))) +
      (∑ x ∈ Finset.range (q + 1),
        ((Nat.choose k x * Nat.choose (d - k) (q - x) : ℕ) : ℝ) * (((d - k - (q - x) : ℕ) : ℝ) * f x)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hsplit, h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hyle : y ≤ q + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
  have hsumy : (y : ℝ) + ((q + 1 - y : ℕ) : ℝ) = ((q + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_sub_of_le hyle
  calc
    ((q + 1 : ℕ) : ℝ) * (((Nat.choose k y * Nat.choose (d - k) (q + 1 - y) : ℕ) : ℝ) * f y)
        = ((y : ℝ) + ((q + 1 - y : ℕ) : ℝ)) *
            ((Nat.choose k y * Nat.choose (d - k) (q + 1 - y) : ℕ) : ℝ) * f y := by rw [hsumy]; ring
    _ = _ := by ring

/-- Exact 1-step difference `errBreadth d k (q + 1) - errBreadth d k q` for any `q + 1 ≤ d, k ≤ d`. -/
lemma errBreadth_step_diff (d k q : ℕ) (hqd : q + 1 ≤ d) (hkd : k ≤ d) :
    errBreadth d k (q + 1) - errBreadth d k q =
      (∑ x ∈ Finset.range (q + 1),
        ((Nat.choose k x * Nat.choose (d - k) (q - x) : ℕ) : ℝ) *
          (((k - x : ℕ) : ℝ) * (condorcetWeight (q + 1) (x + 1) - condorcetWeight q x) +
           ((d - k - (q - x) : ℕ) : ℝ) * (condorcetWeight (q + 1) x - condorcetWeight q x))) /
      (((d - q : ℕ) : ℝ) * (Nat.choose d q : ℝ)) := by
  have hch_q_pos : (0 : ℝ) < (Nat.choose d q : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : q ≤ d)
  have hch_q1_pos : (0 : ℝ) < (Nat.choose d (q + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hqd
  have hdq_pos : (0 : ℝ) < ((d - q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - q)
  have hq1_pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  have hrel : ((d - q : ℕ) : ℝ) * (Nat.choose d q : ℝ) = ((q + 1 : ℕ) : ℝ) * (Nat.choose d (q + 1) : ℝ) := by
    exact_mod_cast choose_mul_step_eq d q
  rw [errBreadth_eq_sum_weight, errBreadth_eq_sum_weight]
  have hLHS1 :
      (∑ y ∈ Finset.range (q + 2),
        ((Nat.choose k y * Nat.choose (d - k) (q + 1 - y) : ℕ) : ℝ) * condorcetWeight (q + 1) y) /
        (Nat.choose d (q + 1) : ℝ) =
      (∑ x ∈ Finset.range (q + 1),
        ((Nat.choose k x * Nat.choose (d - k) (q - x) : ℕ) : ℝ) *
          (((k - x : ℕ) : ℝ) * condorcetWeight (q + 1) (x + 1) +
           ((d - k - (q - x) : ℕ) : ℝ) * condorcetWeight (q + 1) x)) /
        (((d - q : ℕ) : ℝ) * (Nat.choose d q : ℝ)) := by
    rw [hrel, ← hypergeom_step_weighted_sum d k q (condorcetWeight (q + 1))]
    rw [mul_div_mul_left _ _ (ne_of_gt hq1_pos)]
  have hLHS2 :
      (∑ x ∈ Finset.range (q + 1),
        ((Nat.choose k x * Nat.choose (d - k) (q - x) : ℕ) : ℝ) * condorcetWeight q x) /
        (Nat.choose d q : ℝ) =
      (∑ x ∈ Finset.range (q + 1),
        ((Nat.choose k x * Nat.choose (d - k) (q - x) : ℕ) : ℝ) *
          ((((k - x : ℕ) : ℝ) + ((d - k - (q - x) : ℕ) : ℝ)) * condorcetWeight q x)) /
        (((d - q : ℕ) : ℝ) * (Nat.choose d q : ℝ)) := by
    have hnum : ((d - q : ℕ) : ℝ) *
        (∑ x ∈ Finset.range (q + 1),
          ((Nat.choose k x * Nat.choose (d - k) (q - x) : ℕ) : ℝ) * condorcetWeight q x) =
        ∑ x ∈ Finset.range (q + 1),
          ((Nat.choose k x * Nat.choose (d - k) (q - x) : ℕ) : ℝ) *
            ((((k - x : ℕ) : ℝ) + ((d - k - (q - x) : ℕ) : ℝ)) * condorcetWeight q x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxle : x ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      by_cases hxk : x ≤ k
      · by_cases hxq : q - x ≤ d - k
        · have hadd : ((k - x : ℕ) : ℝ) + ((d - k - (q - x) : ℕ) : ℝ) = ((d - q : ℕ) : ℝ) := by
            exact_mod_cast (by omega : (k - x) + (d - k - (q - x)) = d - q)
          rw [hadd]; ring
        · have h0 : Nat.choose (d - k) (q - x) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [h0]
      · have h0 : Nat.choose k x = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h0]
    rw [← hnum, mul_div_mul_left _ _ (ne_of_gt hdq_pos)]
  rw [hLHS1, hLHS2, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => by ring

/-- **Hypergeometric Parity Plateau (`MainTheorem3Spec (3a-2)`):**
    For all `r ≥ 1`, `2r ≤ d`, `k ≤ d`, `errBreadth d k (2r) = errBreadth d k (2r - 1)`. -/
theorem errBreadth_parity_plateau (d k r : ℕ) (hr : 1 ≤ r) (hd : 2 * r ≤ d) (hkd : k ≤ d) :
    errBreadth d k (2 * r) = errBreadth d k (2 * r - 1) := by
  have hsub : errBreadth d k (2 * r) - errBreadth d k (2 * r - 1) = 0 := by
    have h2r : (2 * r - 1) + 1 = 2 * r := by omega
    have hstep := errBreadth_step_diff d k (2 * r - 1) (by omega) hkd
    rw [h2r] at hstep
    rw [hstep]
    suffices hnum : ∑ x ∈ Finset.range (2 * r),
        ((Nat.choose k x * Nat.choose (d - k) (2 * r - 1 - x) : ℕ) : ℝ) *
          (((k - x : ℕ) : ℝ) * (condorcetWeight (2 * r) (x + 1) - condorcetWeight (2 * r - 1) x) +
           ((d - k - (2 * r - 1 - x) : ℕ) : ℝ) *
             (condorcetWeight (2 * r) x - condorcetWeight (2 * r - 1) x)) = 0 by
      rw [hnum, zero_div]
    let g : ℕ → ℝ := fun x =>
      ((Nat.choose k x * Nat.choose (d - k) (2 * r - 1 - x) : ℕ) : ℝ) *
        (((k - x : ℕ) : ℝ) * (condorcetWeight (2 * r) (x + 1) - condorcetWeight (2 * r - 1) x) +
         ((d - k - (2 * r - 1 - x) : ℕ) : ℝ) *
           (condorcetWeight (2 * r) x - condorcetWeight (2 * r - 1) x))
    have hzero : ∀ x ∈ Finset.range (2 * r), x ≠ r - 1 → x ≠ r → g x = 0 := by
      intro x _ h1 h2
      dsimp only [g, condorcetWeight]
      split_ifs <;> first | omega | ring
    have hrm1 : r - 1 ∈ Finset.range (2 * r) := Finset.mem_range.mpr (by omega)
    have hrm : r ∈ Finset.range (2 * r) := Finset.mem_range.mpr (by omega)
    have hne : r - 1 ≠ r := by omega
    have hsum2 : ∑ x ∈ Finset.range (2 * r), g x = g (r - 1) + g r := by
      rw [← Finset.add_sum_erase _ _ hrm1]
      have hrm_er : r ∈ (Finset.range (2 * r)).erase (r - 1) :=
        Finset.mem_erase.mpr ⟨hne.symm, hrm⟩
      rw [← Finset.add_sum_erase _ _ hrm_er]
      have hrest : ∑ x ∈ ((Finset.range (2 * r)).erase (r - 1)).erase r, g x = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxr : x ≠ r := (Finset.mem_erase.mp hx).1
        have hx1 : x ≠ r - 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hxm : x ∈ Finset.range (2 * r) := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
        exact hzero x hxm hx1 hxr
      linarith
    rw [hsum2]
    have hg1 : g (r - 1) = (1 / 2 : ℝ) * (r : ℝ) * (Nat.choose k r : ℝ) * (Nat.choose (d - k) r : ℝ) := by
      have hw1 : condorcetWeight (2 * r) ((r - 1) + 1) = 1 / 2 := by
        unfold condorcetWeight; split_ifs <;> first | omega | rfl
      have hw2 : condorcetWeight (2 * r - 1) (r - 1) = 0 := by
        unfold condorcetWeight; split_ifs <;> first | omega | rfl
      have hw3 : condorcetWeight (2 * r) (r - 1) = 0 := by
        unfold condorcetWeight; split_ifs <;> first | omega | rfl
      have hsub1 : 2 * r - 1 - (r - 1) = r := by omega
      have hch : (((k - (r - 1)) * Nat.choose k (r - 1) : ℕ) : ℝ) = ((r * Nat.choose k r : ℕ) : ℝ) := by
        have h := nat_sub_mul_choose_eq k (r - 1)
        have hr1 : (r - 1) + 1 = r := by omega
        rw [hr1] at h; exact_mod_cast h
      dsimp only [g]
      rw [hw1, hw2, hw3, hsub1]
      push_cast at hch ⊢
      calc
        (Nat.choose k (r - 1) : ℝ) * (Nat.choose (d - k) r : ℝ) *
            (((k - (r - 1) : ℕ) : ℝ) * (1 / 2 - 0) + ((d - k - r : ℕ) : ℝ) * (0 - 0))
            = (1 / 2 : ℝ) * (((k - (r - 1) : ℕ) : ℝ) * (Nat.choose k (r - 1) : ℝ)) *
                (Nat.choose (d - k) r : ℝ) := by ring
        _ = (1 / 2 : ℝ) * ((r : ℝ) * (Nat.choose k r : ℝ)) * (Nat.choose (d - k) r : ℝ) := by rw [hch]
        _ = _ := by ring
    have hg2 : g r = -((1 / 2 : ℝ) * (r : ℝ) * (Nat.choose k r : ℝ) * (Nat.choose (d - k) r : ℝ)) := by
      have hw1 : condorcetWeight (2 * r) (r + 1) = 1 := by
        unfold condorcetWeight; split_ifs <;> first | omega | rfl
      have hw2 : condorcetWeight (2 * r - 1) r = 1 := by
        unfold condorcetWeight; split_ifs <;> first | omega | rfl
      have hw3 : condorcetWeight (2 * r) r = 1 / 2 := by
        unfold condorcetWeight; split_ifs <;> first | omega | rfl
      have hsub2 : 2 * r - 1 - r = r - 1 := by omega
      have hch : (((d - k - (r - 1)) * Nat.choose (d - k) (r - 1) : ℕ) : ℝ) =
          ((r * Nat.choose (d - k) r : ℕ) : ℝ) := by
        have h := nat_sub_mul_choose_eq (d - k) (r - 1)
        have hr1 : (r - 1) + 1 = r := by omega
        rw [hr1] at h; exact_mod_cast h
      dsimp only [g]
      rw [hw1, hw2, hw3, hsub2]
      push_cast at hch ⊢
      calc
        (Nat.choose k r : ℝ) * (Nat.choose (d - k) (r - 1) : ℝ) *
            (((k - r : ℕ) : ℝ) * (1 - 1) + ((d - k - (r - 1) : ℕ) : ℝ) * (1 / 2 - 1))
            = -(1 / 2 : ℝ) * (Nat.choose k r : ℝ) *
                (((d - k - (r - 1) : ℕ) : ℝ) * (Nat.choose (d - k) (r - 1) : ℝ)) := by ring
        _ = -(1 / 2 : ℝ) * (Nat.choose k r : ℝ) * ((r : ℝ) * (Nat.choose (d - k) r : ℝ)) := by rw [hch]
        _ = _ := by ring
    linarith
  linarith

/-- **Hypergeometric Condorcet Step (`MainTheorem3Spec (3a-3)`):**
    Exact closed-form change `errBreadth d k (2r - 1) - errBreadth d k (2r + 1)` with sign `(d - 2k)`. -/
theorem errBreadth_condorcet_step (d k r : ℕ) (hr : 1 ≤ r) (hd : 2 * r + 1 ≤ d) (hkd : k ≤ d) :
    errBreadth d k (2 * r - 1) - errBreadth d k (2 * r + 1) =
      ((r : ℝ) * (Nat.choose k r : ℝ) * (Nat.choose (d - k) r : ℝ)) /
        ((Nat.choose d (2 * r - 1) : ℝ) * ((d - 2 * r + 1 : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ)) *
        ((d : ℝ) - 2 * (k : ℝ)) := by
  rw [← errBreadth_parity_plateau d k r hr (by omega) hkd]
  have hstep := errBreadth_step_diff d k (2 * r) hd hkd
  let g : ℕ → ℝ := fun x =>
    ((Nat.choose k x * Nat.choose (d - k) (2 * r - x) : ℕ) : ℝ) *
      (((k - x : ℕ) : ℝ) * (condorcetWeight (2 * r + 1) (x + 1) - condorcetWeight (2 * r) x) +
       ((d - k - (2 * r - x) : ℕ) : ℝ) * (condorcetWeight (2 * r + 1) x - condorcetWeight (2 * r) x))
  have hsum_eq : ∑ x ∈ Finset.range (2 * r + 1), g x = g r := by
    have hrm : r ∈ Finset.range (2 * r + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hrm]
    have hrest : ∑ x ∈ (Finset.range (2 * r + 1)).erase r, g x = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hne : x ≠ r := (Finset.mem_erase.mp hx).1
      dsimp only [g, condorcetWeight]
      split_ifs <;> first | omega | ring
    linarith
  have hgr : g r = -((1 / 2 : ℝ) * (Nat.choose k r : ℝ) * (Nat.choose (d - k) r : ℝ) *
      ((d : ℝ) - 2 * (k : ℝ))) := by
    have hw1 : condorcetWeight (2 * r + 1) (r + 1) = 1 := by
      unfold condorcetWeight; split_ifs <;> first | omega | rfl
    have hw2 : condorcetWeight (2 * r) r = 1 / 2 := by
      unfold condorcetWeight; split_ifs <;> first | omega | rfl
    have hw3 : condorcetWeight (2 * r + 1) r = 0 := by
      unfold condorcetWeight; split_ifs <;> first | omega | rfl
    have hsub : 2 * r - r = r := by omega
    dsimp only [g]
    rw [hw1, hw2, hw3, hsub]
    by_cases hrk : r ≤ k
    · by_cases hrdk : r ≤ d - k
      · have hdiff : ((k - r : ℕ) : ℝ) - ((d - k - r : ℕ) : ℝ) = -((d : ℝ) - 2 * (k : ℝ)) := by
          rw [Nat.cast_sub hrk, Nat.cast_sub hrdk, Nat.cast_sub hkd]; ring
        push_cast
        calc
          (Nat.choose k r : ℝ) * (Nat.choose (d - k) r : ℝ) *
              (((k - r : ℕ) : ℝ) * (1 - 1 / 2) + ((d - k - r : ℕ) : ℝ) * (0 - 1 / 2))
              = (1 / 2 : ℝ) * (Nat.choose k r : ℝ) * (Nat.choose (d - k) r : ℝ) *
                  (((k - r : ℕ) : ℝ) - ((d - k - r : ℕ) : ℝ)) := by ring
          _ = _ := by rw [hdiff]; ring
      · have h0 : Nat.choose (d - k) r = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h0]
    · have h0 : Nat.choose k r = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0]
  have hrel : ((d - 2 * r + 1 : ℕ) : ℝ) * (Nat.choose d (2 * r - 1) : ℝ) =
      (2 * (r : ℝ)) * (Nat.choose d (2 * r) : ℝ) := by
    have h := choose_mul_step_eq d (2 * r - 1)
    have h1 : d - (2 * r - 1) = d - 2 * r + 1 := by omega
    have h2 : (2 * r - 1) + 1 = 2 * r := by omega
    rw [h1, h2] at h
    exact_mod_cast h
  have hch1_pos : (0 : ℝ) < (Nat.choose d (2 * r - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hch2_pos : (0 : ℝ) < (Nat.choose d (2 * r) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hd1_pos : (0 : ℝ) < ((d - 2 * r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 2 * r + 1)
  have hd0_pos : (0 : ℝ) < ((d - 2 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 2 * r)
  have hneg : errBreadth d k (2 * r) - errBreadth d k (2 * r + 1) = -(errBreadth d k (2 * r + 1) - errBreadth d k (2 * r)) := by ring
  rw [hneg, hstep]
  change -((∑ x ∈ Finset.range (2 * r + 1), g x) / (((d - 2 * r : ℕ) : ℝ) * (Nat.choose d (2 * r) : ℝ))) = _
  rw [hsum_eq, hgr]
  field_simp [ne_of_gt hch1_pos, ne_of_gt hch2_pos, ne_of_gt hd1_pos, ne_of_gt hd0_pos]
  calc
    (Nat.choose k r : ℝ) * (Nat.choose (d - k) r : ℝ) * ((d : ℝ) - 2 * (k : ℝ)) *
        (Nat.choose d (2 * r - 1) : ℝ) * ((d - 2 * r + 1 : ℕ) : ℝ)
        = (Nat.choose k r : ℝ) * (Nat.choose (d - k) r : ℝ) * ((d : ℝ) - 2 * (k : ℝ)) *
            (((d - 2 * r + 1 : ℕ) : ℝ) * (Nat.choose d (2 * r - 1) : ℝ)) := by ring
    _ = (Nat.choose k r : ℝ) * (Nat.choose (d - k) r : ℝ) * ((d : ℝ) - 2 * (k : ℝ)) *
            (2 * (r : ℝ) * (Nat.choose d (2 * r) : ℝ)) := by rw [hrel]
    _ = _ := by ring

/-! ### 3. Binomial-Unimodality Likelihood Ratio (`MainTheorem3Spec (3a-4)`) -/

lemma choose_le_choose_succ_of_two_mul_lt (N j : ℕ) (hj : 2 * j + 1 ≤ N) :
    Nat.choose N j ≤ Nat.choose N (j + 1) := by
  have h := nat_sub_mul_choose_eq N j
  have hle : (j + 1) * Nat.choose N j ≤ (N - j) * Nat.choose N j :=
    Nat.mul_le_mul_right _ (by omega)
  rw [h] at hle
  exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos j)

lemma choose_mono_le_half (N a b : ℕ) (hab : a ≤ b) (hb : 2 * b ≤ N) :
    Nat.choose N a ≤ Nat.choose N b := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.le_zero.mp hab
    subst ha; exact le_rfl
  | succ b' ih =>
    by_cases hlt : a ≤ b'
    · exact le_trans (ih hlt (by omega)) (choose_le_choose_succ_of_two_mul_lt N b' (by omega))
    · have ha : a = b' + 1 := by omega
      subst ha; exact le_rfl

lemma choose_le_choose_of_add_le (N a b : ℕ) (hab : a ≤ b) (hsum : a + b ≤ N) :
    Nat.choose N a ≤ Nat.choose N b := by
  by_cases hb : 2 * b ≤ N
  · exact choose_mono_le_half N a b hab hb
  · have hbN : b ≤ N := by omega
    rw [← Nat.choose_symm hbN]
    exact choose_mono_le_half N a (N - b) (by omega) (by omega)

/-- **Binomial-Unimodality Likelihood Ratio (`MainTheorem3Spec (3a-4)`):**
    Whenever `2k < d` and `h > s / 2`, observing `h` matches favors `v` over `u`. -/
theorem binomial_unimodality_likelihood_ratio (d k s h : ℕ)
    (h2k : 2 * k < d) (_hs1 : 1 ≤ s) (_hsd : s ≤ d) (hsh : s < 2 * h) (_hhs : h ≤ s) :
    (if h ≤ k then Nat.choose (d - s) (k - h) else 0) ≤
      (if s ≤ k + h then Nat.choose (d - s) (k + h - s) else 0) := by
  by_cases hhk : h ≤ k
  · have hskh : s ≤ k + h := by omega
    simp only [hhk, hskh, ↓reduceIte]
    exact choose_le_choose_of_add_le (d - s) (k - h) (k + h - s) (by omega) (by omega)
  · simp [hhk]

/-! ### 4. Universal Breadth Optimality Upper Bound via Exact `OracleTree` History Induction -/

def u1Count (d k m l : ℕ) : ℕ :=
  if l ≤ k then Nat.choose (d - (m + l)) (k - l) else 0

lemma u1Count_pascal (d k m l : ℕ) (hml : m + l < d) :
    u1Count d k m l = u1Count d k (m + 1) l + u1Count d k m (l + 1) := by
  unfold u1Count
  by_cases hlt : l < k
  · have hl1 : l + 1 ≤ k := hlt
    have hl0 : l ≤ k := le_of_lt hlt
    simp only [hl0, hl1, ↓reduceIte]
    have hN : d - (m + l) = (d - (m + 1 + l)) + 1 := by omega
    have hN2 : d - (m + (l + 1)) = d - (m + 1 + l) := by omega
    have hK : k - l = (k - (l + 1)) + 1 := by omega
    rw [hN, hN2, hK, Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one]
    omega
  · by_cases heq : l = k
    · subst heq
      have hnot : ¬ (l + 1 ≤ l) := by omega
      simp [hnot]
    · have h1 : ¬ (l ≤ k) := by omega
      have h2 : ¬ (l + 1 ≤ k) := by omega
      simp [h1, h2]

/-- Exact minimum Bayes error count achievable with `r` remaining base-oracle queries
    starting from `m` matches with `v` and `l` matches with `u` inside a `d`-bit disagreement set. -/
def bayesErrNat (d k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, m, l => min (u1Count d k m l) (u1Count d k l m)
  | r + 1, m, l =>
    if m + l < d then
      bayesErrNat d k r (m + 1) l + bayesErrNat d k r m (l + 1)
    else
      bayesErrNat d k r m l

lemma bayesErrNat_succ_le (d k r m l : ℕ) :
    bayesErrNat d k (r + 1) m l ≤ bayesErrNat d k r m l := by
  induction r generalizing m l with
  | zero =>
    simp only [bayesErrNat]
    split_ifs with hml
    · have h1 := u1Count_pascal d k m l hml
      have h2 := u1Count_pascal d k l m (by omega)
      have h1' : u1Count d k (l + 1) m = u1Count d k (l + 1) m := rfl
      have hcomm1 : u1Count d k l (m + 1) = u1Count d k l (m + 1) := rfl
      omega
    · exact le_rfl
  | succ r' ih =>
    by_cases hml : m + l < d
    · simp only [bayesErrNat, hml, ↓reduceIte]
      exact Nat.add_le_add (ih (m + 1) l) (ih m (l + 1))
    · simp only [bayesErrNat, hml, ↓reduceIte]
      exact le_rfl

lemma bayesErrNat_antitone (d k m l : ℕ) {r1 r2 : ℕ} (hr : r1 ≤ r2) :
    bayesErrNat d k r2 m l ≤ bayesErrNat d k r1 m l := by
  induction hr with
  | refl => exact le_rfl
  | step _ ih => exact le_trans (bayesErrNat_succ_le d k _ m l) ih

lemma bayesErrNat_binom_expansion (d k s m l : ℕ) (hs : s + m + l ≤ d) :
    bayesErrNat d k s m l =
      ∑ h ∈ Finset.range (s + 1), Nat.choose s h * bayesErrNat d k 0 (m + h) (l + (s - h)) := by
  induction s generalizing m l with
  | zero => simp
  | succ s' ih =>
    have hml : m + l < d := by omega
    have hstep : bayesErrNat d k (s' + 1) m l =
        bayesErrNat d k s' (m + 1) l + bayesErrNat d k s' m (l + 1) := by
      simp [bayesErrNat, hml]
    rw [hstep, ih (m + 1) l (by omega), ih m (l + 1) (by omega)]
    have hRHS : ∑ h ∈ Finset.range (s' + 2),
        Nat.choose (s' + 1) h * bayesErrNat d k 0 (m + h) (l + (s' + 1 - h)) =
        bayesErrNat d k 0 m (l + (s' + 1)) +
        (∑ h ∈ Finset.range s',
          (Nat.choose s' h + Nat.choose s' (h + 1)) *
            bayesErrNat d k 0 (m + (h + 1)) (l + (s' - h))) +
        bayesErrNat d k 0 (m + (s' + 1)) l := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, Nat.sub_zero,
        add_zero, one_mul]
      have hmid : ∑ h ∈ Finset.range s',
          Nat.choose (s' + 1) (h + 1) * bayesErrNat d k 0 (m + (h + 1)) (l + (s' + 1 - (h + 1))) =
          ∑ h ∈ Finset.range s',
            (Nat.choose s' h + Nat.choose s' (h + 1)) *
              bayesErrNat d k 0 (m + (h + 1)) (l + (s' - h)) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Nat.choose_succ_succ]
        have hsub : s' + 1 - (h + 1) = s' - h := by omega
        rw [hsub]
      rw [hmid]; ring
    have hA : ∑ h ∈ Finset.range (s' + 1),
        Nat.choose s' h * bayesErrNat d k 0 (m + 1 + h) (l + (s' - h)) =
        (∑ h ∈ Finset.range s',
          Nat.choose s' h * bayesErrNat d k 0 (m + (h + 1)) (l + (s' - h))) +
        bayesErrNat d k 0 (m + (s' + 1)) l := by
      rw [Finset.sum_range_succ]
      simp only [Nat.choose_self, Nat.sub_self, add_zero, one_mul]
      congr 1
      · refine Finset.sum_congr rfl fun h _ => ?_
        have hm : m + 1 + h = m + (h + 1) := by omega
        rw [hm]
      · have hm : m + 1 + s' = m + (s' + 1) := by omega
        rw [hm]
    have hB : ∑ h ∈ Finset.range (s' + 1),
        Nat.choose s' h * bayesErrNat d k 0 (m + h) (l + 1 + (s' - h)) =
        bayesErrNat d k 0 m (l + (s' + 1)) +
        ∑ h ∈ Finset.range s',
          Nat.choose s' (h + 1) * bayesErrNat d k 0 (m + (h + 1)) (l + (s' - h)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.sub_zero, add_zero, one_mul]
      have hmid : ∑ h ∈ Finset.range s',
          Nat.choose s' (h + 1) * bayesErrNat d k 0 (m + (h + 1)) (l + 1 + (s' - (h + 1))) =
          ∑ h ∈ Finset.range s',
            Nat.choose s' (h + 1) * bayesErrNat d k 0 (m + (h + 1)) (l + (s' - h)) := by
        refine Finset.sum_congr rfl fun h hh => ?_
        have hhlt : h < s' := Finset.mem_range.mp hh
        have hl : l + 1 + (s' - (h + 1)) = l + (s' - h) := by omega
        rw [hl]
      rw [hmid, add_comm]
      have hl0 : l + 1 + s' = l + (s' + 1) := by omega
      rw [hl0]
    rw [hA, hB]
    have hRHS' : ∑ h ∈ Finset.range (s' + 1 + 1),
        Nat.choose (s' + 1) h * bayesErrNat d k 0 (m + h) (l + (s' + 1 - h)) =
        bayesErrNat d k 0 m (l + (s' + 1)) +
        (∑ h ∈ Finset.range s',
          (Nat.choose s' h + Nat.choose s' (h + 1)) *
            bayesErrNat d k 0 (m + (h + 1)) (l + (s' - h))) +
        bayesErrNat d k 0 (m + (s' + 1)) l := hRHS
    rw [hRHS']
    have hcomb : ∑ h ∈ Finset.range s',
        (Nat.choose s' h + Nat.choose s' (h + 1)) * bayesErrNat d k 0 (m + (h + 1)) (l + (s' - h)) =
        (∑ h ∈ Finset.range s', Nat.choose s' h * bayesErrNat d k 0 (m + (h + 1)) (l + (s' - h))) +
        (∑ h ∈ Finset.range s', Nat.choose s' (h + 1) * bayesErrNat d k 0 (m + (h + 1)) (l + (s' - h))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ => Nat.add_mul _ _ _
    rw [hcomb]; ring

lemma choose_hypergeom_symm (d k q h : ℕ) (hqd : q ≤ d) (hkd : k ≤ d) (hhq : h ≤ q) :
    Nat.choose d q * (Nat.choose q h * (if h ≤ k then Nat.choose (d - q) (k - h) else 0)) =
      Nat.choose d k * (Nat.choose k h * Nat.choose (d - k) (q - h)) := by
  by_cases hhk : h ≤ k
  · simp only [hhk, ↓reduceIte]
    have hL : Nat.choose d q * Nat.choose q h = Nat.choose d h * Nat.choose (d - h) (q - h) :=
      Nat.choose_mul (n := d) hhq
    have hR : Nat.choose d k * Nat.choose k h = Nat.choose d h * Nat.choose (d - h) (k - h) :=
      Nat.choose_mul (n := d) hhk
    have hcore : Nat.choose (d - h) (q - h) * Nat.choose (d - q) (k - h) =
        Nat.choose (d - h) (k - h) * Nat.choose (d - k) (q - h) := by
      by_cases hle : (q - h) + (k - h) ≤ d - h
      · have h1 : Nat.choose (d - h) ((q - h) + (k - h)) * Nat.choose ((q - h) + (k - h)) (q - h) =
            Nat.choose (d - h) (q - h) * Nat.choose ((d - h) - (q - h)) (k - h) := by
          have := Nat.choose_mul (n := d - h) (Nat.le_add_right (q - h) (k - h))
          simpa [Nat.add_sub_cancel_left] using this
        have h2 : Nat.choose (d - h) ((k - h) + (q - h)) * Nat.choose ((k - h) + (q - h)) (k - h) =
            Nat.choose (d - h) (k - h) * Nat.choose ((d - h) - (k - h)) (q - h) := by
          have := Nat.choose_mul (n := d - h) (Nat.le_add_right (k - h) (q - h))
          simpa [Nat.add_sub_cancel_left] using this
        have hsym : Nat.choose ((q - h) + (k - h)) (q - h) = Nat.choose ((k - h) + (q - h)) (k - h) := by
          have h1s := Nat.choose_symm (Nat.le_add_right (q - h) (k - h))
          rw [Nat.add_sub_cancel_left] at h1s
          rw [Nat.add_comm (k - h) (q - h)]
          exact h1s.symm
        have hsub1 : (d - h) - (q - h) = d - q := by omega
        have hsub2 : (d - h) - (k - h) = d - k := by omega
        rw [hsub1] at h1
        rw [hsub2] at h2
        rw [← h1, ← h2, hsym, Nat.add_comm (k - h) (q - h)]
      · have h01 : Nat.choose (d - q) (k - h) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have h02 : Nat.choose (d - k) (q - h) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h01, h02]
    calc
      Nat.choose d q * (Nat.choose q h * Nat.choose (d - q) (k - h))
          = (Nat.choose d q * Nat.choose q h) * Nat.choose (d - q) (k - h) := by ring
      _ = Nat.choose d h * (Nat.choose (d - h) (q - h) * Nat.choose (d - q) (k - h)) := by rw [hL]; ring
      _ = Nat.choose d h * (Nat.choose (d - h) (k - h) * Nat.choose (d - k) (q - h)) := by rw [hcore]
      _ = (Nat.choose d h * Nat.choose (d - h) (k - h)) * Nat.choose (d - k) (q - h) := by ring
      _ = (Nat.choose d k * Nat.choose k h) * Nat.choose (d - k) (q - h) := by rw [← hR]
      _ = Nat.choose d k * (Nat.choose k h * Nat.choose (d - k) (q - h)) := by ring
  · simp only [hhk, ↓reduceIte, mul_zero]
    have h0 : Nat.choose k h = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h0]

/-- Exact link between `bayesErrNat d k q 0 0` and `2 * errBreadth d k q * choose d k`. -/
lemma bayesErrNat_eq_two_mul_errBreadth (d k q : ℕ) (h2k : 2 * k < d) (hq1 : 1 ≤ q) (hqd : q ≤ d) :
    (bayesErrNat d k q 0 0 : ℝ) = 2 * errBreadth d k q * (Nat.choose d k : ℝ) := by
  have hkd : k ≤ d := by omega
  have hch_q_pos : (0 : ℝ) < (Nat.choose d q : ℝ) := by exact_mod_cast Nat.choose_pos hqd
  rw [bayesErrNat_binom_expansion d k q 0 0 (by omega)]
  have hterm : ∀ h ∈ Finset.range (q + 1),
      (Nat.choose q h * bayesErrNat d k 0 (0 + h) (0 + (q - h)) : ℕ) =
        (if q < 2 * h then Nat.choose q h * (if h ≤ k then Nat.choose (d - q) (k - h) else 0)
         else if 2 * h = q then Nat.choose q h * (if h ≤ k then Nat.choose (d - q) (k - h) else 0)
         else Nat.choose q h * (if q - h ≤ k then Nat.choose (d - q) (k - (q - h)) else 0)) := by
    intro h hh
    have hhq : h ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
    have hsum : h + (q - h) = q := Nat.add_sub_of_le hhq
    have hsum' : (q - h) + h = q := by omega
    simp only [zero_add, bayesErrNat, u1Count, hsum, hsum']
    by_cases hgt : q < 2 * h
    · simp only [hgt, ↓reduceIte]
      have hle := binomial_unimodality_likelihood_ratio d k q h h2k hq1 hqd hgt hhq
      have hsub : k + h - q = k - (q - h) := by omega
      have hiff : q ≤ k + h ↔ q - h ≤ k := by omega
      have hmin : min (if q - h ≤ k then Nat.choose (d - q) (k - (q - h)) else 0)
          (if h ≤ k then Nat.choose (d - q) (k - h) else 0) =
          (if h ≤ k then Nat.choose (d - q) (k - h) else 0) := by
        apply min_eq_right
        simpa only [hiff, hsub] using hle
      rw [hmin]
    · by_cases heq : 2 * h = q
      · simp only [heq, Nat.lt_irrefl, ↓reduceIte]
        have hqh : q - h = h := by omega
        rw [hqh, min_self]
      · simp only [hgt, heq, ↓reduceIte]
        have hlt : q < 2 * (q - h) := by omega
        have hle := binomial_unimodality_likelihood_ratio d k q (q - h) h2k hq1 hqd hlt (Nat.sub_le q h)
        have hsub : k + (q - h) - q = k - h := by omega
        have hiff : q ≤ k + (q - h) ↔ h ≤ k := by omega
        have hmin : min (if q - h ≤ k then Nat.choose (d - q) (k - (q - h)) else 0)
            (if h ≤ k then Nat.choose (d - q) (k - h) else 0) =
            (if q - h ≤ k then Nat.choose (d - q) (k - (q - h)) else 0) := by
          apply min_eq_left
          simpa only [hiff, hsub] using hle
        rw [hmin]
  let f : ℕ → ℝ := fun h =>
    ((Nat.choose q h * (if h ≤ k then Nat.choose (d - q) (k - h) else 0) : ℕ) : ℝ)
  have hsumR : ((∑ h ∈ Finset.range (q + 1),
      Nat.choose q h * bayesErrNat d k 0 (0 + h) (0 + (q - h)) : ℕ) : ℝ) =
      2 * ∑ h ∈ Finset.range (q + 1), f h * condorcetWeight q h := by
    rw [Finset.sum_congr rfl hterm, Nat.cast_sum]
    have hrefl : ∑ h ∈ Finset.range (q + 1),
        (if ¬ q < 2 * h ∧ ¬ 2 * h = q then
          ((Nat.choose q h * (if q - h ≤ k then Nat.choose (d - q) (k - (q - h)) else 0) : ℕ) : ℝ)
         else 0) =
        ∑ h ∈ Finset.range (q + 1), (if q < 2 * h then f h else 0) := by
      refine Finset.sum_bij (fun h _ => q - h) ?_ ?_ ?_ ?_
      · intro h hh; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hh; omega)
      · intro h1 hh1 h2 hh2 heq
        have := Finset.mem_range.mp hh1; have := Finset.mem_range.mp hh2; omega
      · intro y hy
        have hyq : y ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
        exact ⟨q - y, Finset.mem_range.mpr (by omega), by omega⟩
      · intro h hh
        have hhq : h ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
        have hch : Nat.choose q (q - h) = Nat.choose q h := Nat.choose_symm hhq
        dsimp only [f]
        split_ifs <;> first | omega | simp [hch]
    have hsplit : ∑ h ∈ Finset.range (q + 1),
        ((if q < 2 * h then Nat.choose q h * (if h ≤ k then Nat.choose (d - q) (k - h) else 0)
          else if 2 * h = q then Nat.choose q h * (if h ≤ k then Nat.choose (d - q) (k - h) else 0)
          else Nat.choose q h * (if q - h ≤ k then Nat.choose (d - q) (k - (q - h)) else 0) : ℕ) : ℝ) =
        (∑ h ∈ Finset.range (q + 1), (if q < 2 * h then f h else 0)) +
        (∑ h ∈ Finset.range (q + 1), (if 2 * h = q then f h else 0)) +
        (∑ h ∈ Finset.range (q + 1),
          (if ¬ q < 2 * h ∧ ¬ 2 * h = q then
            ((Nat.choose q h * (if q - h ≤ k then Nat.choose (d - q) (k - (q - h)) else 0) : ℕ) : ℝ)
           else 0)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      dsimp only [f]
      by_cases hgt : q < 2 * h
      · have hne : ¬ (2 * h = q) := by omega
        simp [hgt, hne]
      · by_cases heq : 2 * h = q
        · simp [heq]
        · simp [hgt, heq]
    rw [hsplit, hrefl, Finset.mul_sum]
    have hR : ∑ h ∈ Finset.range (q + 1), 2 * (f h * condorcetWeight q h) =
        (∑ h ∈ Finset.range (q + 1), (if q < 2 * h then f h else 0)) +
        (∑ h ∈ Finset.range (q + 1), (if 2 * h = q then f h else 0)) +
        (∑ h ∈ Finset.range (q + 1), (if q < 2 * h then f h else 0)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      unfold condorcetWeight
      split_ifs <;> first | omega | ring
    rw [hR]
  rw [hsumR, errBreadth_eq_sum_weight]
  have hmul : (Nat.choose d q : ℝ) * (∑ h ∈ Finset.range (q + 1), f h * condorcetWeight q h) =
      (Nat.choose d k : ℝ) * ∑ h ∈ Finset.range (q + 1),
        ((Nat.choose k h * Nat.choose (d - k) (q - h) : ℕ) : ℝ) * condorcetWeight q h := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh => ?_
    have hhq : h ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
    have hsym : (Nat.choose d q : ℝ) * f h =
        (Nat.choose d k : ℝ) * ((Nat.choose k h * Nat.choose (d - k) (q - h) : ℕ) : ℝ) := by
      dsimp only [f]
      exact_mod_cast choose_hypergeom_symm d k q h hqd hkd hhq
    calc
      (Nat.choose d q : ℝ) * (f h * condorcetWeight q h)
          = ((Nat.choose d q : ℝ) * f h) * condorcetWeight q h := by ring
      _ = ((Nat.choose d k : ℝ) * ((Nat.choose k h * Nat.choose (d - k) (q - h) : ℕ) : ℝ)) * condorcetWeight q h := by rw [hsym]
      _ = _ := by ring
  field_simp [ne_of_gt hch_q_pos]
  linarith [hmul]

lemma oracleTree_accProb_mem_Icc {n : ℕ} (T : OracleTree n) (hV : T.Valid)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (x : BitVecN n) (S : Finset (Fin n)) :
    0 ≤ T.accProb γ x S ∧ T.accProb γ x S ≤ 1 := by
  induction T with
  | mk op k ih =>
    cases op with
    | leaf p => exact hV
    | query i =>
      have h1 := ih (true, x i) (hV (true, x i))
      have h2 := ih (false, xorSet x S i) (hV (false, xorSet x S i))
      simp only [OracleTree.accProb]
      constructor <;> nlinarith
    | chance m w =>
      rcases hV with ⟨hw0, hw1, hkV⟩
      simp only [OracleTree.accProb]
      constructor
      · exact Finset.sum_nonneg fun j _ => mul_nonneg (hw0 j) (ih j (hkV j)).1
      · calc
          ∑ j : Fin m, w j * OracleTree.accProb γ x S (k j) ≤ ∑ j : Fin m, w j * 1 :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j (hkV j)).2 (hw0 j)
          _ = 1 := by simp [hw1]

def histU1 {n : ℕ} (D : Finset (Fin n)) (k : ℕ) (M N : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (D.powersetCard k).filter (fun S => Disjoint M S ∧ N ⊆ S)

def histU0 {n : ℕ} (D : Finset (Fin n)) (k : ℕ) (M N : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (D.powersetCard k).filter (fun S => M ⊆ S ∧ Disjoint N S)

lemma histU0_eq_histU1 {n : ℕ} (D : Finset (Fin n)) (k : ℕ) (M N : Finset (Fin n)) :
    histU0 D k M N = histU1 D k N M := by
  ext S; simp only [histU0, histU1, Finset.mem_filter, and_comm]

lemma histU1_card {n : ℕ} (D : Finset (Fin n)) (k : ℕ) (M N : Finset (Fin n))
    (hMD : M ⊆ D) (hND : N ⊆ D) (hdisj : Disjoint M N) :
    (histU1 D k M N).card = u1Count D.card k M.card N.card := by
  unfold u1Count
  by_cases hNk : N.card ≤ k
  · simp only [hNk, ↓reduceIte]
    have hbij : (histU1 D k M N).card = ((D \ (M ∪ N)).powersetCard (k - N.card)).card := by
      refine Finset.card_bij (fun S _ => S \ N) ?_ ?_ ?_
      · intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hSp, hMS, hNS⟩
        rcases Finset.mem_powersetCard.mp hSp with ⟨hSD, hSc⟩
        refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
        · intro x hx
          rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxN⟩
          refine Finset.mem_sdiff.mpr ⟨hSD hxS, ?_⟩
          rw [Finset.mem_union]; push Not
          exact ⟨fun hxM => Finset.disjoint_left.mp hMS hxM hxS, hxN⟩
        · have := Finset.card_sdiff_add_card_eq_card hNS; omega
      · intro S1 hS1 S2 hS2 heq
        have h1 : N ⊆ S1 := (Finset.mem_filter.mp hS1).2.2
        have h2 : N ⊆ S2 := (Finset.mem_filter.mp hS2).2.2
        rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
      · intro T hT
        rcases Finset.mem_powersetCard.mp hT with ⟨hTD, hTc⟩
        have hTN : Disjoint T N := Finset.disjoint_left.mpr fun x hxT hxN =>
          (Finset.mem_sdiff.mp (hTD hxT)).2 (Finset.mem_union_right M hxN)
        have hMT : Disjoint M T := Finset.disjoint_left.mpr fun x hxM hxT =>
          (Finset.mem_sdiff.mp (hTD hxT)).2 (Finset.mem_union_left N hxM)
        refine ⟨T ∪ N, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_, Finset.subset_union_right⟩, ?_⟩
        · exact Finset.union_subset (Finset.Subset.trans hTD Finset.sdiff_subset) hND
        · rw [Finset.card_union_of_disjoint hTN, hTc]; omega
        · exact Finset.disjoint_union_right.mpr ⟨hMT, hdisj⟩
        · exact Finset.union_sdiff_cancel_right hTN
    rw [hbij, Finset.card_powersetCard]
    have hcard : (D \ (M ∪ N)).card = D.card - (M.card + N.card) := by
      have hsub : M ∪ N ⊆ D := Finset.union_subset hMD hND
      have h1 := Finset.card_sdiff_add_card_eq_card hsub
      have h2 := Finset.card_union_of_disjoint hdisj
      omega
    rw [hcard]
  · simp only [hNk, ↓reduceIte]
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun S hS => ?_)
    rcases Finset.mem_filter.mp hS with ⟨hSp, _, hNS⟩
    have hSc := (Finset.mem_powersetCard.mp hSp).2
    have hle := Finset.card_le_card hNS
    omega

lemma histU1_sum_split {n : ℕ} (D : Finset (Fin n)) (k : ℕ) (M N : Finset (Fin n))
    (i : Fin n) (g : Finset (Fin n) → ℝ) :
    ∑ S ∈ histU1 D k M N, g S =
      (∑ S ∈ histU1 D k (insert i M) N, g S) + (∑ S ∈ histU1 D k M (insert i N), g S) := by
  have h1 : histU1 D k (insert i M) N = (histU1 D k M N).filter (fun S => i ∉ S) := by
    ext S; simp only [histU1, Finset.mem_filter, Finset.disjoint_insert_left]; tauto
  have h2 : histU1 D k M (insert i N) = (histU1 D k M N).filter (fun S => i ∈ S) := by
    ext S; simp only [histU1, Finset.mem_filter, Finset.insert_subset_iff]; tauto
  rw [h1, h2, add_comm]
  exact (Finset.sum_filter_add_sum_filter_not (histU1 D k M N) (fun S => i ∈ S) g).symm

lemma histU0_sum_split {n : ℕ} (D : Finset (Fin n)) (k : ℕ) (M N : Finset (Fin n))
    (i : Fin n) (g : Finset (Fin n) → ℝ) :
    ∑ S ∈ histU0 D k M N, g S =
      (∑ S ∈ histU0 D k (insert i M) N, g S) + (∑ S ∈ histU0 D k M (insert i N), g S) := by
  rw [histU0_eq_histU1, histU0_eq_histU1, histU0_eq_histU1, add_comm]
  exact histU1_sum_split D k N M i g

/-- Distinct-coordinate budget along any path never exceeds total query depth. -/
lemma oracleTree_distinctQueryBound_le_queryDepth {n : ℕ} (T : OracleTree n) :
    ∀ seen : Finset (Fin n), T.distinctQueryBound seen ≤ T.queryDepth := by
  induction T with
  | mk op sub ih =>
    intro seen; cases op with
    | leaf _ => exact le_rfl
    | query i =>
      simp only [OracleTree.distinctQueryBound, OracleTree.queryDepth]
      have h1 := ih (true, true) (insert i seen); have h2 := ih (true, false) (insert i seen)
      have h3 := ih (false, true) (insert i seen); have h4 := ih (false, false) (insert i seen)
      split_ifs <;> omega
    | chance m w =>
      simp only [OracleTree.distinctQueryBound, OracleTree.queryDepth]
      exact Finset.sup_le fun j _ => le_trans (ih j seen)
        (Finset.le_sup (f := fun j => OracleTree.queryDepth (sub j)) (Finset.mem_univ j))

/-- Exact inductive bound on any adaptive randomized `OracleTree` tracking total query depth `r`
    (for `(1 - γ)^r`) and distinct-coordinate budget `s` (for `bayesErrNat D.card k s`). -/
theorem oracleTree_hist_bound {n k : ℕ} {u v : BitVecN n} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (T : OracleTree n) (hV : T.Valid) :
    ∀ (r s : ℕ) (seen M N : Finset (Fin n)),
      T.queryDepth ≤ r → T.distinctQueryBound seen ≤ s →
      M ⊆ disagreeSet u v → N ⊆ disagreeSet u v → Disjoint M N →
      (∀ x ∈ disagreeSet u v, x ∈ seen ↔ x ∈ M ∪ N) →
      (∑ S ∈ histU1 (disagreeSet u v) k M N, T.accProb γ v S) -
      (∑ S ∈ histU0 (disagreeSet u v) k M N, T.accProb γ u S) ≤
        ((histU1 (disagreeSet u v) k M N).card : ℝ) -
        (1 - γ) ^ r * (bayesErrNat (disagreeSet u v).card k s M.card N.card : ℝ) := by
  set D := disagreeSet u v
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  have h1γ_le : 1 - γ ≤ 1 := by linarith
  induction T with
  | mk op sub ih =>
    intro r s seen M N hdep hdist hMD hND hdisj hseen
    cases op with
    | leaf p =>
      rcases hV with ⟨hp0, hp1⟩
      simp only [OracleTree.accProb, Finset.sum_const, nsmul_eq_mul]
      have hU1c : (histU1 D k M N).card = u1Count D.card k M.card N.card :=
        histU1_card D k M N hMD hND hdisj
      have hU0c : (histU0 D k M N).card = u1Count D.card k N.card M.card := by
        rw [histU0_eq_histU1]; exact histU1_card D k N M hND hMD hdisj.symm
      have hmin : ((bayesErrNat D.card k s M.card N.card : ℕ) : ℝ) ≤
          min ((histU1 D k M N).card : ℝ) ((histU0 D k M N).card : ℝ) := by
        have hle : bayesErrNat D.card k s M.card N.card ≤ bayesErrNat D.card k 0 M.card N.card :=
          bayesErrNat_antitone D.card k M.card N.card (Nat.zero_le s)
        have hleR : (bayesErrNat D.card k s M.card N.card : ℝ) ≤
            (min (u1Count D.card k M.card N.card) (u1Count D.card k N.card M.card) : ℕ) := by
          exact_mod_cast hle
        rw [hU1c, hU0c]
        simpa only [Nat.cast_min] using hleR
      have hpow : (1 - γ) ^ r ≤ 1 := pow_le_one₀ h1γ h1γ_le
      have hprod : (1 - γ) ^ r * (bayesErrNat D.card k s M.card N.card : ℝ) ≤
          min ((histU1 D k M N).card : ℝ) ((histU0 D k M N).card : ℝ) :=
        le_trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hpow) hmin
      have hleaf : ((histU1 D k M N).card : ℝ) * p - ((histU0 D k M N).card : ℝ) * p ≤
          ((histU1 D k M N).card : ℝ) - min ((histU1 D k M N).card : ℝ) ((histU0 D k M N).card : ℝ) := by
        rcases le_total ((histU1 D k M N).card : ℝ) ((histU0 D k M N).card : ℝ) with hle | hge
        · rw [min_eq_left hle]; nlinarith
        · rw [min_eq_right hge]; nlinarith
      linarith
    | chance m w =>
      rcases hV with ⟨hw0, hw1, hsubV⟩
      have hdep' : ∀ j : Fin m, OracleTree.queryDepth (sub j) ≤ r := fun j =>
        le_trans (Finset.le_sup (f := fun j => OracleTree.queryDepth (sub j)) (Finset.mem_univ j)) hdep
      have hdist' : ∀ j : Fin m, OracleTree.distinctQueryBound seen (sub j) ≤ s := fun j =>
        le_trans (Finset.le_sup (f := fun j => OracleTree.distinctQueryBound seen (sub j)) (Finset.mem_univ j)) hdist
      have hswap1 : ∑ S ∈ histU1 D k M N, OracleTree.accProb γ v S ⟨.chance m w, sub⟩ =
          ∑ j : Fin m, w j * ∑ S ∈ histU1 D k M N, OracleTree.accProb γ v S (sub j) := by
        simp only [OracleTree.accProb]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      have hswap0 : ∑ S ∈ histU0 D k M N, OracleTree.accProb γ u S ⟨.chance m w, sub⟩ =
          ∑ j : Fin m, w j * ∑ S ∈ histU0 D k M N, OracleTree.accProb γ u S (sub j) := by
        simp only [OracleTree.accProb]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      rw [hswap1, hswap0, ← Finset.sum_sub_distrib]
      calc
        ∑ j : Fin m, (w j * ∑ S ∈ histU1 D k M N, OracleTree.accProb γ v S (sub j) -
            w j * ∑ S ∈ histU0 D k M N, OracleTree.accProb γ u S (sub j))
            ≤ ∑ j : Fin m, w j * (((histU1 D k M N).card : ℝ) -
                (1 - γ) ^ r * (bayesErrNat D.card k s M.card N.card : ℝ)) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [← mul_sub]
              exact mul_le_mul_of_nonneg_left
                (ih j (hsubV j) r s seen M N (hdep' j) (hdist' j) hMD hND hdisj hseen) (hw0 j)
        _ = ((histU1 D k M N).card : ℝ) -
              (1 - γ) ^ r * (bayesErrNat D.card k s M.card N.card : ℝ) := by
              rw [← Finset.sum_mul, hw1, one_mul]
    | query i =>
      rcases r with _ | r'
      · exfalso; simp only [OracleTree.queryDepth] at hdep; omega
      have hdep_o : ∀ o : Bool × Bool, OracleTree.queryDepth (sub o) ≤ r' := by
        intro o; simp only [OracleTree.queryDepth] at hdep
        rcases o with ⟨b1, b2⟩; cases b1 <;> cases b2 <;> omega
      have hrew : (∑ S ∈ histU1 D k M N, OracleTree.accProb γ v S ⟨.query i, sub⟩) -
          (∑ S ∈ histU0 D k M N, OracleTree.accProb γ u S ⟨.query i, sub⟩) =
          γ * ((∑ S ∈ histU1 D k M N, OracleTree.accProb γ v S (sub (true, v i))) -
               (∑ S ∈ histU0 D k M N, OracleTree.accProb γ u S (sub (true, u i)))) +
          (1 - γ) * ((∑ S ∈ histU1 D k M N, OracleTree.accProb γ v S (sub (false, xorSet v S i))) -
                     (∑ S ∈ histU0 D k M N, OracleTree.accProb γ u S (sub (false, xorSet u S i)))) := by
        simp only [OracleTree.accProb, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      rw [hrew]
      have hgold_triv : (∑ S ∈ histU1 D k M N, OracleTree.accProb γ v S (sub (true, v i))) -
          (∑ S ∈ histU0 D k M N, OracleTree.accProb γ u S (sub (true, u i))) ≤ ((histU1 D k M N).card : ℝ) := by
        have h1 : ∑ S ∈ histU1 D k M N, OracleTree.accProb γ v S (sub (true, v i)) ≤ ((histU1 D k M N).card : ℝ) := by
          calc
            ∑ S ∈ histU1 D k M N, OracleTree.accProb γ v S (sub (true, v i)) ≤ ∑ _S ∈ histU1 D k M N, (1 : ℝ) :=
              Finset.sum_le_sum fun S _ => (oracleTree_accProb_mem_Icc _ (hV _) hγ0 hγ1 v S).2
            _ = ((histU1 D k M N).card : ℝ) := by simp
        have h0 : 0 ≤ ∑ S ∈ histU0 D k M N, OracleTree.accProb γ u S (sub (true, u i)) :=
          Finset.sum_nonneg fun S _ => (oracleTree_accProb_mem_Icc _ (hV _) hγ0 hγ1 u S).1
        linarith
      by_cases hiD : i ∈ D
      · have hne : u i ≠ v i := (Finset.mem_filter.mp hiD).2
        have hu_eq : u i = !v i := bool_eq_not_of_ne hne
        have hv_eq : (!u i) = v i := by rw [hu_eq, Bool.not_not]
        by_cases hiM : i ∈ M
        · have hiSeen : i ∈ seen := (hseen i hiD).mpr (Finset.mem_union_left N hiM)
          have hdist_o : ∀ o : Bool × Bool, OracleTree.distinctQueryBound seen (sub o) ≤ s := by
            intro o; simp only [OracleTree.distinctQueryBound, hiSeen, ↓reduceIte,
              Finset.insert_eq_of_mem hiSeen, zero_add] at hdist
            rcases o with ⟨b1, b2⟩; cases b1 <;> cases b2 <;> omega
          have hb1 : ∑ S ∈ histU1 D k M N, OracleTree.accProb γ v S (sub (false, xorSet v S i)) =
              ∑ S ∈ histU1 D k M N, OracleTree.accProb γ v S (sub (false, v i)) := by
            refine Finset.sum_congr rfl fun S hS => ?_
            have hiS : i ∉ S := Finset.disjoint_left.mp (Finset.mem_filter.mp hS).2.1 hiM
            simp [xorSet, hiS]
          have hb0 : ∑ S ∈ histU0 D k M N, OracleTree.accProb γ u S (sub (false, xorSet u S i)) =
              ∑ S ∈ histU0 D k M N, OracleTree.accProb γ u S (sub (false, v i)) := by
            refine Finset.sum_congr rfl fun S hS => ?_
            have hiS : i ∈ S := (Finset.mem_filter.mp hS).2.1 hiM
            simp [xorSet, hiS, hv_eq]
          rw [hb1, hb0]
          have hbase := ih (false, v i) (hV _) r' s seen M N (hdep_o _) (hdist_o _) hMD hND hdisj hseen
          have h1 := mul_le_mul_of_nonneg_left hgold_triv hγ0
          have h2 := mul_le_mul_of_nonneg_left hbase h1γ
          have hpow : (1 - γ) * (1 - γ) ^ r' = (1 - γ) ^ (r' + 1) := by rw [pow_succ']
          nlinarith [h1, h2, hpow]
        · by_cases hiN : i ∈ N
          · have hiSeen : i ∈ seen := (hseen i hiD).mpr (Finset.mem_union_right M hiN)
            have hdist_o : ∀ o : Bool × Bool, OracleTree.distinctQueryBound seen (sub o) ≤ s := by
              intro o; simp only [OracleTree.distinctQueryBound, hiSeen, ↓reduceIte,
                Finset.insert_eq_of_mem hiSeen, zero_add] at hdist
              rcases o with ⟨b1, b2⟩; cases b1 <;> cases b2 <;> omega
            have hb1 : ∑ S ∈ histU1 D k M N, OracleTree.accProb γ v S (sub (false, xorSet v S i)) =
                ∑ S ∈ histU1 D k M N, OracleTree.accProb γ v S (sub (false, u i)) := by
              refine Finset.sum_congr rfl fun S hS => ?_
              have hiS : i ∈ S := (Finset.mem_filter.mp hS).2.2 hiN
              simp [xorSet, hiS, hu_eq]
            have hb0 : ∑ S ∈ histU0 D k M N, OracleTree.accProb γ u S (sub (false, xorSet u S i)) =
                ∑ S ∈ histU0 D k M N, OracleTree.accProb γ u S (sub (false, u i)) := by
              refine Finset.sum_congr rfl fun S hS => ?_
              have hiS : i ∉ S := Finset.disjoint_left.mp (Finset.mem_filter.mp hS).2.2 hiN
              simp [xorSet, hiS]
            rw [hb1, hb0]
            have hbase := ih (false, u i) (hV _) r' s seen M N (hdep_o _) (hdist_o _) hMD hND hdisj hseen
            have h1 := mul_le_mul_of_nonneg_left hgold_triv hγ0
            have h2 := mul_le_mul_of_nonneg_left hbase h1γ
            have hpow : (1 - γ) * (1 - γ) ^ r' = (1 - γ) ^ (r' + 1) := by rw [pow_succ']
            nlinarith [h1, h2, hpow]
          · -- Fresh coordinate `i ∈ D \ (M ∪ N)` consumes 1 unit of distinct-coordinate budget `s`
            have hiNotSeen : i ∉ seen := fun h => by
              rcases Finset.mem_union.mp ((hseen i hiD).mp h) with hM | hN
              · exact hiM hM
              · exact hiN hN
            rcases s with _ | s'
            · exfalso; simp only [OracleTree.distinctQueryBound, hiNotSeen, ↓reduceIte] at hdist; omega
            have hdist_o : ∀ o : Bool × Bool, OracleTree.distinctQueryBound (insert i seen) (sub o) ≤ s' := by
              intro o; simp only [OracleTree.distinctQueryBound, hiNotSeen, ↓reduceIte] at hdist
              rcases o with ⟨b1, b2⟩; cases b1 <;> cases b2 <;> omega
            have hseenM : ∀ x ∈ D, x ∈ insert i seen ↔ x ∈ insert i M ∪ N := fun x hxD => by
              simp only [Finset.mem_insert, Finset.mem_union, hseen x hxD]; tauto
            have hseenN : ∀ x ∈ D, x ∈ insert i seen ↔ x ∈ M ∪ insert i N := fun x hxD => by
              simp only [Finset.mem_insert, Finset.mem_union, hseen x hxD]; tauto
            have hltD : M.card + N.card < D.card := by
              have hnotMN : i ∉ M ∪ N := by simp [hiM, hiN]
              have hsub : insert i (M ∪ N) ⊆ D := Finset.insert_subset hiD (Finset.union_subset hMD hND)
              have hc := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem hnotMN, Finset.card_union_of_disjoint hdisj] at hc; omega
            have h1M : ∑ S ∈ histU1 D k (insert i M) N, OracleTree.accProb γ v S (sub (false, xorSet v S i)) =
                ∑ S ∈ histU1 D k (insert i M) N, OracleTree.accProb γ v S (sub (false, v i)) := by
              refine Finset.sum_congr rfl fun S hS => ?_
              have hiS : i ∉ S := Finset.disjoint_left.mp (Finset.mem_filter.mp hS).2.1 (Finset.mem_insert_self i M)
              simp [xorSet, hiS]
            have h1N : ∑ S ∈ histU1 D k M (insert i N), OracleTree.accProb γ v S (sub (false, xorSet v S i)) =
                ∑ S ∈ histU1 D k M (insert i N), OracleTree.accProb γ v S (sub (false, u i)) := by
              refine Finset.sum_congr rfl fun S hS => ?_
              have hiS : i ∈ S := (Finset.mem_filter.mp hS).2.2 (Finset.mem_insert_self i N)
              simp [xorSet, hiS, hu_eq]
            have h0M : ∑ S ∈ histU0 D k (insert i M) N, OracleTree.accProb γ u S (sub (false, xorSet u S i)) =
                ∑ S ∈ histU0 D k (insert i M) N, OracleTree.accProb γ u S (sub (false, v i)) := by
              refine Finset.sum_congr rfl fun S hS => ?_
              have hiS : i ∈ S := (Finset.mem_filter.mp hS).2.1 (Finset.mem_insert_self i M)
              simp [xorSet, hiS, hv_eq]
            have h0N : ∑ S ∈ histU0 D k M (insert i N), OracleTree.accProb γ u S (sub (false, xorSet u S i)) =
                ∑ S ∈ histU0 D k M (insert i N), OracleTree.accProb γ u S (sub (false, u i)) := by
              refine Finset.sum_congr rfl fun S hS => ?_
              have hiS : i ∉ S := Finset.disjoint_left.mp (Finset.mem_filter.mp hS).2.2 (Finset.mem_insert_self i N)
              simp [xorSet, hiS]
            have hihM := ih (false, v i) (hV _) r' s' (insert i seen) (insert i M) N (hdep_o _) (hdist_o _)
              (Finset.insert_subset hiD hMD) hND (Finset.disjoint_insert_left.mpr ⟨hiN, hdisj⟩) hseenM
            have hihN := ih (false, u i) (hV _) r' s' (insert i seen) M (insert i N) (hdep_o _) (hdist_o _)
              hMD (Finset.insert_subset hiD hND) (Finset.disjoint_insert_right.mpr ⟨hiM, hdisj⟩) hseenN
            rw [Finset.card_insert_of_notMem hiM] at hihM
            rw [Finset.card_insert_of_notMem hiN] at hihN
            have hcardSplit : ((histU1 D k M N).card : ℝ) =
                ((histU1 D k (insert i M) N).card : ℝ) + ((histU1 D k M (insert i N)).card : ℝ) := by
              simpa using histU1_sum_split D k M N i (fun _ => (1 : ℝ))
            have hstepErr : (bayesErrNat D.card k (s' + 1) M.card N.card : ℝ) =
                (bayesErrNat D.card k s' (M.card + 1) N.card : ℝ) +
                (bayesErrNat D.card k s' M.card (N.card + 1) : ℝ) := by
              have h : bayesErrNat D.card k (s' + 1) M.card N.card =
                  bayesErrNat D.card k s' (M.card + 1) N.card +
                  bayesErrNat D.card k s' M.card (N.card + 1) := by simp [bayesErrNat, hltD]
              exact_mod_cast h
            have hbase : (∑ S ∈ histU1 D k M N, OracleTree.accProb γ v S (sub (false, xorSet v S i))) -
                (∑ S ∈ histU0 D k M N, OracleTree.accProb γ u S (sub (false, xorSet u S i))) ≤
                ((histU1 D k M N).card : ℝ) -
                (1 - γ) ^ r' * (bayesErrNat D.card k (s' + 1) M.card N.card : ℝ) := by
              rw [histU1_sum_split D k M N i, histU0_sum_split D k M N i, h1M, h1N, h0M, h0N,
                hstepErr, mul_add]
              linarith [hihM, hihN, hcardSplit]
            have h1 := mul_le_mul_of_nonneg_left hgold_triv hγ0
            have h2 := mul_le_mul_of_nonneg_left hbase h1γ
            have hpow : (1 - γ) * (1 - γ) ^ r' = (1 - γ) ^ (r' + 1) := by rw [pow_succ']
            nlinarith [h1, h2, hpow]
      · -- Coordinate outside `D`: `u i = v i` and `i ∉ S` for all `S ∈ D.powersetCard k`
        have huv : u i = v i := by by_contra hne; exact hiD (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        have hb1 : ∑ S ∈ histU1 D k M N, OracleTree.accProb γ v S (sub (false, xorSet v S i)) =
            ∑ S ∈ histU1 D k M N, OracleTree.accProb γ v S (sub (false, v i)) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          have hiS : i ∉ S := fun h => hiD ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1 h)
          simp [xorSet, hiS]
        have hb0 : ∑ S ∈ histU0 D k M N, OracleTree.accProb γ u S (sub (false, xorSet u S i)) =
            ∑ S ∈ histU0 D k M N, OracleTree.accProb γ u S (sub (false, v i)) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          have hiS : i ∉ S := fun h => hiD ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1 h)
          simp [xorSet, hiS, huv]
        rw [huv, hb1, hb0]
        have hpow_le : (1 - γ) ^ (r' + 1) ≤ (1 - γ) ^ r' := by
          rw [pow_succ']; exact mul_le_of_le_one_left (pow_nonneg h1γ _) h1γ_le
        by_cases hiSeen : i ∈ seen
        · have hdist_o : ∀ o : Bool × Bool, OracleTree.distinctQueryBound seen (sub o) ≤ s := by
            intro o; simp only [OracleTree.distinctQueryBound, hiSeen, ↓reduceIte,
              Finset.insert_eq_of_mem hiSeen, zero_add] at hdist
            rcases o with ⟨b1, b2⟩; cases b1 <;> cases b2 <;> omega
          have hgold := ih (true, v i) (hV _) r' s seen M N (hdep_o _) (hdist_o _) hMD hND hdisj hseen
          have hbase := ih (false, v i) (hV _) r' s seen M N (hdep_o _) (hdist_o _) hMD hND hdisj hseen
          have h1 := mul_le_mul_of_nonneg_left hgold hγ0
          have h2 := mul_le_mul_of_nonneg_left hbase h1γ
          have herr_le : (1 - γ) ^ (r' + 1) * (bayesErrNat D.card k s M.card N.card : ℝ) ≤
              (1 - γ) ^ r' * (bayesErrNat D.card k s M.card N.card : ℝ) :=
            mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)
          linarith [h1, h2, herr_le]
        · rcases s with _ | s'
          · exfalso; simp only [OracleTree.distinctQueryBound, hiSeen, ↓reduceIte] at hdist; omega
          have hdist_o : ∀ o : Bool × Bool, OracleTree.distinctQueryBound (insert i seen) (sub o) ≤ s' := by
            intro o; simp only [OracleTree.distinctQueryBound, hiSeen, ↓reduceIte] at hdist
            rcases o with ⟨b1, b2⟩; cases b1 <;> cases b2 <;> omega
          have hseen' : ∀ x ∈ D, x ∈ insert i seen ↔ x ∈ M ∪ N := fun x hxD => by
            have hxi : x ≠ i := fun h => hiD (h ▸ hxD)
            simp only [Finset.mem_insert, hxi, false_or, hseen x hxD]
          have hgold := ih (true, v i) (hV _) r' s' (insert i seen) M N (hdep_o _) (hdist_o _) hMD hND hdisj hseen'
          have hbase := ih (false, v i) (hV _) r' s' (insert i seen) M N (hdep_o _) (hdist_o _) hMD hND hdisj hseen'
          have h1 := mul_le_mul_of_nonneg_left hgold hγ0
          have h2 := mul_le_mul_of_nonneg_left hbase h1γ
          have hmono : (1 - γ) ^ (r' + 1) * (bayesErrNat D.card k (s' + 1) M.card N.card : ℝ) ≤
              (1 - γ) ^ (r' + 1) * (bayesErrNat D.card k s' M.card N.card : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast bayesErrNat_succ_le D.card k s' M.card N.card) (pow_nonneg h1γ _)
          have herr_le : (1 - γ) ^ (r' + 1) * (bayesErrNat D.card k (s' + 1) M.card N.card : ℝ) ≤
              (1 - γ) ^ r' * (bayesErrNat D.card k s' M.card N.card : ℝ) :=
            le_trans hmono (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _))
          linarith [h1, h2, herr_le]

/-- **Distinct-Support Breadth Upper Bound:** every judge-unaware adaptive `q`-query protocol
    whose paths touch at most `s` distinct coordinates satisfies `Δ ≤ 1 - 2 (1 - γ)^q errBreadth d k s`. -/
theorem debate_breadth_upper_distinct {n d k q s R : ℕ} {Msg : Type} (P : PromisePair n) (γ : ℝ)
    (_hP : P.Valid) (hsep : P.HasExactSep d) (h2k : 2 * k < d) (hs1 : 1 ≤ s) (hsd : s ≤ d)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (prot : DebateProtocol n Msg R) (Δ : ℝ)
    (hprot : prot.Valid P q) (hdist : ∀ τ, (prot.V τ).maxDistinctQueries ≤ s)
    (hgap : DebateAchievesGap P k γ prot Δ) :
    Δ ≤ 1 - 2 * (1 - γ) ^ q * errBreadth d k s := by
  obtain ⟨u, hu, v, hv, hdistUV⟩ := hsep.2
  set D := disagreeSet u v
  have hDcard : D.card = d := hdistUV
  have hkd : k ≤ d := by omega
  set U : Finset (Finset (Fin n)) := D.powersetCard k
  have hUcard : U.card = Nat.choose d k := by rw [Finset.card_powersetCard, hDcard]
  have hUpos : (0 : ℝ) < (U.card : ℝ) := by rw [hUcard]; exact_mod_cast Nat.choose_pos hkd
  have hUsub : U ⊆ powersetLe k Finset.univ := fun S hS =>
    mem_powersetLe.mpr ⟨Finset.subset_univ _, le_of_eq (Finset.mem_powersetCard.mp hS).2⟩
  let wU : Finset (Fin n) → ℝ := fun S => if S ∈ U then 1 / (U.card : ℝ) else 0
  have hwU : IsFinsetProbDist (powersetLe k Finset.univ) wU := by
    refine ⟨fun S _ => by dsimp [wU]; split_ifs <;> positivity,
      fun S hS => by have hne : S ∉ U := fun h => hS (hUsub h); simp [wU, hne], ?_⟩
    have hsum : ∑ S ∈ powersetLe k Finset.univ, wU S = ∑ S ∈ U, (1 / (U.card : ℝ)) := by
      dsimp [wU]; rw [← Finset.sum_filter]
      have hf : (powersetLe k Finset.univ).filter (fun S => S ∈ U) = U := by
        ext S; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hUsub h, h⟩⟩
      rw [hf]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, one_div, mul_inv_cancel₀ (ne_of_gt hUpos)]
  rcases hgap with ⟨c, sVal, hc, hsVal, hcs⟩
  have havgEq : ∀ (T : OracleTree n) (x : BitVecN n),
      ∑ S ∈ powersetLe k Finset.univ, wU S * T.accProb γ x S =
        (∑ S ∈ U, T.accProb γ x S) / (U.card : ℝ) := by
    intro T x; dsimp [wU]
    have h1 : ∑ S ∈ powersetLe k Finset.univ,
        (if S ∈ U then 1 / (U.card : ℝ) else 0) * T.accProb γ x S =
        ∑ S ∈ U, (1 / (U.card : ℝ)) * T.accProb γ x S := by
      have : ∀ S ∈ powersetLe k Finset.univ,
          (if S ∈ U then 1 / (U.card : ℝ) else 0) * T.accProb γ x S =
          if S ∈ U then (1 / (U.card : ℝ)) * T.accProb γ x S else 0 := fun S _ => by split_ifs <;> simp
      rw [Finset.sum_congr rfl this, ← Finset.sum_filter]
      have hf : (powersetLe k Finset.univ).filter (fun S => S ∈ U) = U := by
        ext S; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hUsub h, h⟩⟩
      rw [hf]
    rw [h1, ← Finset.mul_sum, one_div, inv_mul_eq_div]
  have htree : ∀ τ, (∑ S ∈ powersetLe k Finset.univ, wU S * (prot.V τ).accProb γ v S) -
      (∑ S ∈ powersetLe k Finset.univ, wU S * (prot.V τ).accProb γ u S) ≤
      1 - 2 * (1 - γ) ^ q * errBreadth d k s := by
    intro τ
    rw [havgEq (prot.V τ) v, havgEq (prot.V τ) u, ← sub_div, div_le_iff₀ hUpos]
    have hbd := oracleTree_hist_bound (k := k) (u := u) (v := v) hγ0 hγ1 (prot.V τ) (hprot.1 τ).1
      q s ∅ ∅ ∅ (hprot.1 τ).2 (hdist τ) (Finset.empty_subset _) (Finset.empty_subset _)
      (Finset.disjoint_empty_left ∅) (fun _ _ => by simp)
    have hU1eq : histU1 (disagreeSet u v) k ∅ ∅ = U := by ext S; simp [histU1, U, D]
    have hU0eq : histU0 (disagreeSet u v) k ∅ ∅ = U := by ext S; simp [histU0, U, D]
    have hDcard' : (disagreeSet u v).card = d := hDcard
    simp only [hU1eq, hU0eq, hDcard', Finset.card_empty] at hbd
    rw [bayesErrNat_eq_two_mul_errBreadth d k s h2k hs1 hsd] at hbd
    have hUcardR : (U.card : ℝ) = (Nat.choose d k : ℝ) := by exact_mod_cast hUcard
    rw [hUcardR] at hbd ⊢
    linarith
  have h1 : c ≤ ∑ S ∈ powersetLe k Finset.univ, wU S *
      debateAccProb prot.V γ v S (prot.honestP1 v) (prot.honestP0 u) := by
    calc
      c = ∑ S ∈ powersetLe k Finset.univ, wU S * c := by rw [← Finset.sum_mul, hwU.2.2, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left
          (hc v hv (prot.honestP0 u) (hprot.2.2 u hu) S (mem_powersetLe.mp hS).2) (hwU.1 S hS)
  have h0 : ∑ S ∈ powersetLe k Finset.univ, wU S *
      debateAccProb prot.V γ u S (prot.honestP1 v) (prot.honestP0 u) ≤ sVal := by
    calc
      _ ≤ ∑ S ∈ powersetLe k Finset.univ, wU S * sVal := Finset.sum_le_sum fun S hS =>
          mul_le_mul_of_nonneg_left
            (hsVal u hu (prot.honestP1 v) (hprot.2.1 v hv) S (mem_powersetLe.mp hS).2) (hwU.1 S hS)
      _ = sVal := by rw [← Finset.sum_mul, hwU.2.2, one_mul]
  have hdiff : (∑ S ∈ powersetLe k Finset.univ, wU S *
      debateAccProb prot.V γ v S (prot.honestP1 v) (prot.honestP0 u)) -
      (∑ S ∈ powersetLe k Finset.univ, wU S *
        debateAccProb prot.V γ u S (prot.honestP1 v) (prot.honestP0 u)) ≤
      1 - 2 * (1 - γ) ^ q * errBreadth d k s := by
    simp only [debateAccProb, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := powersetLe k Finset.univ)]
    have hswap : ∀ x : BitVecN n,
        ∑ a, ∑ S ∈ powersetLe k Finset.univ, ∑ b, wU S * ((prot.honestP1 v).w a * (prot.honestP0 u).w b *
          (prot.V (runTranscript ((prot.honestP1 v).strat a) ((prot.honestP0 u).strat b))).accProb γ x S) =
        ∑ a, ∑ b, (prot.honestP1 v).w a * (prot.honestP0 u).w b *
          (∑ S ∈ powersetLe k Finset.univ, wU S *
            (prot.V (runTranscript ((prot.honestP1 v).strat a) ((prot.honestP0 u).strat b))).accProb γ x S) := by
      intro x; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => by ring
    rw [hswap v, hswap u, ← Finset.sum_sub_distrib]
    have hstep : ∑ a, ((∑ b, (prot.honestP1 v).w a * (prot.honestP0 u).w b *
          ∑ S ∈ powersetLe k Finset.univ, wU S * (prot.V (runTranscript ((prot.honestP1 v).strat a) ((prot.honestP0 u).strat b))).accProb γ v S) -
        (∑ b, (prot.honestP1 v).w a * (prot.honestP0 u).w b *
          ∑ S ∈ powersetLe k Finset.univ, wU S * (prot.V (runTranscript ((prot.honestP1 v).strat a) ((prot.honestP0 u).strat b))).accProb γ u S)) ≤
        ∑ a, ∑ b, (prot.honestP1 v).w a * (prot.honestP0 u).w b * (1 - 2 * (1 - γ) ^ q * errBreadth d k s) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (htree _) (mul_nonneg ((hprot.2.1 v hv).1 a) ((hprot.2.2 u hu).1 b))
    have hrhs : ∑ a, ∑ b, (prot.honestP1 v).w a * (prot.honestP0 u).w b * (1 - 2 * (1 - γ) ^ q * errBreadth d k s) =
        1 - 2 * (1 - γ) ^ q * errBreadth d k s := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, (hprot.2.2 u hu).2, mul_one, (hprot.2.1 v hv).2, one_mul]
    linarith
  linarith

/-- **Universal Breadth Optimality Upper Bound (`MainTheorem3Spec (3a-5, Upper)`):**
    Every judge-unaware adaptive randomized `R`-round Debate protocol of depth `≤ q`
    satisfies `Δ ≤ 1 - 2 (1 - γ)^q errBreadth d k q`. -/
theorem debate_breadth_upper {n d k q R : ℕ} {Msg : Type} (P : PromisePair n) (γ : ℝ)
    (hP : P.Valid) (hsep : P.HasExactSep d) (h2k : 2 * k < d) (hq1 : 1 ≤ q) (hqd : q ≤ d)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (prot : DebateProtocol n Msg R) (Δ : ℝ)
    (hprot : prot.Valid P q) (hgap : DebateAchievesGap P k γ prot Δ) :
    Δ ≤ 1 - 2 * (1 - γ) ^ q * errBreadth d k q :=
  debate_breadth_upper_distinct P γ hP hsep h2k hq1 hqd hγ0 hγ1 prot Δ hprot
    (fun τ => le_trans (oracleTree_distinctQueryBound_le_queryDepth (prot.V τ) ∅) (hprot.1 τ).2) hgap

/-! ### 5. Pure Breadth + `EOM` Lower Bound, Strict Dominance & Parity-Plateau Break -/

lemma condorcetWeight_mono {q x1 x2 : ℕ} (h : x1 ≤ x2) :
    condorcetWeight q x1 ≤ condorcetWeight q x2 := by
  unfold condorcetWeight; split_ifs <;> first | omega | norm_num

lemma condorcetWeight_nonneg (q x : ℕ) : 0 ≤ condorcetWeight q x := by
  unfold condorcetWeight; split_ifs <;> norm_num

lemma errBreadth_succ_d_le (d k q : ℕ) (hq1 : 1 ≤ q) (hqd : q ≤ d) (hkd : k ≤ d) :
    errBreadth (d + 1) k q ≤ errBreadth d k q := by
  set q' := q - 1
  have hqq' : q' + 1 = q := by omega
  have hch_d1 : (0 : ℝ) < (Nat.choose (d + 1) q : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hch_d : (0 : ℝ) < (Nat.choose d q : ℝ) := by exact_mod_cast Nat.choose_pos hqd
  have hch_dq' : (0 : ℝ) < (Nat.choose d q' : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hdq'_pos : (0 : ℝ) < ((d - q' : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - q')
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hstep := hypergeom_step_weighted_sum d k q' (condorcetWeight q)
  have hqq'2 : q' + 2 = q + 1 := by omega
  rw [hqq', hqq'2] at hstep
  have hmono_sum :
      ((d - q' : ℕ) : ℝ) * ∑ x ∈ Finset.range q,
        ((Nat.choose k x * Nat.choose (d - k) (q' - x) : ℕ) : ℝ) * condorcetWeight q x ≤
      (q : ℝ) * ∑ y ∈ Finset.range (q + 1),
        ((Nat.choose k y * Nat.choose (d - k) (q - y) : ℕ) : ℝ) * condorcetWeight q y := by
    rw [hstep, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have hxle : x ≤ q' := by have := Finset.mem_range.mp hx; omega
    by_cases hxk : x ≤ k
    · by_cases hxq : q' - x ≤ d - k
      · have hadd : ((d - q' : ℕ) : ℝ) = ((k - x : ℕ) : ℝ) + ((d - k - (q' - x) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : d - q' = (k - x) + (d - k - (q' - x)))
        have hw : condorcetWeight q x ≤ condorcetWeight q (x + 1) := condorcetWeight_mono (Nat.le_succ x)
        have hcoeff_nn : 0 ≤ ((Nat.choose k x * Nat.choose (d - k) (q' - x) : ℕ) : ℝ) := Nat.cast_nonneg _
        have hbr : ((d - q' : ℕ) : ℝ) * condorcetWeight q x ≤
            ((k - x : ℕ) : ℝ) * condorcetWeight q (x + 1) +
            ((d - k - (q' - x) : ℕ) : ℝ) * condorcetWeight q x := by
          rw [hadd]; nlinarith [Nat.cast_nonneg (α := ℝ) (k - x)]
        have hmul := mul_le_mul_of_nonneg_left hbr hcoeff_nn
        linarith
      · have h0 : Nat.choose (d - k) (q' - x) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h0]
    · have h0 : Nat.choose k x = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0]
  have hrel : ((d - q' : ℕ) : ℝ) * (Nat.choose d q' : ℝ) = (q : ℝ) * (Nat.choose d q : ℝ) := by
    have h := choose_mul_step_eq d q'
    rw [hqq'] at h
    exact_mod_cast h
  have hpart2 : ∑ x ∈ Finset.range q,
      ((Nat.choose k x * Nat.choose (d - k) (q' - x) : ℕ) : ℝ) * condorcetWeight q x ≤
      (Nat.choose d q' : ℝ) * errBreadth d k q := by
    rw [errBreadth_eq_sum_weight]
    have hmul : ((d - q' : ℕ) : ℝ) * (Nat.choose d q : ℝ) *
        (∑ x ∈ Finset.range q,
          ((Nat.choose k x * Nat.choose (d - k) (q' - x) : ℕ) : ℝ) * condorcetWeight q x) ≤
        ((d - q' : ℕ) : ℝ) * (Nat.choose d q : ℝ) *
        ((Nat.choose d q' : ℝ) *
          ((∑ y ∈ Finset.range (q + 1),
            ((Nat.choose k y * Nat.choose (d - k) (q - y) : ℕ) : ℝ) * condorcetWeight q y) /
          (Nat.choose d q : ℝ))) := by
      have hLHS := mul_le_mul_of_nonneg_left hmono_sum (le_of_lt hch_d)
      have hEq : ((d - q' : ℕ) : ℝ) * (Nat.choose d q : ℝ) *
          ((Nat.choose d q' : ℝ) *
            ((∑ y ∈ Finset.range (q + 1),
              ((Nat.choose k y * Nat.choose (d - k) (q - y) : ℕ) : ℝ) * condorcetWeight q y) /
            (Nat.choose d q : ℝ))) =
          (Nat.choose d q : ℝ) * ((q : ℝ) * ∑ y ∈ Finset.range (q + 1),
            ((Nat.choose k y * Nat.choose (d - k) (q - y) : ℕ) : ℝ) * condorcetWeight q y) := by
        field_simp [ne_of_gt hch_d]
        calc
          ((d - q' : ℕ) : ℝ) * (Nat.choose d q' : ℝ) *
              ∑ x ∈ Finset.range (q + 1),
                ((Nat.choose k x * Nat.choose (d - k) (q - x) : ℕ) : ℝ) * condorcetWeight q x
              = ((q : ℝ) * (Nat.choose d q : ℝ)) *
                ∑ x ∈ Finset.range (q + 1),
                  ((Nat.choose k x * Nat.choose (d - k) (q - x) : ℕ) : ℝ) * condorcetWeight q x := by rw [hrel]
          _ = _ := by ring
      rw [hEq]; linarith
    exact le_of_mul_le_mul_left hmul (mul_pos hdq'_pos hch_d)
  have hpascal : ∑ x ∈ Finset.range (q + 1),
      ((Nat.choose k x * Nat.choose (d + 1 - k) (q - x) : ℕ) : ℝ) * condorcetWeight q x =
      (∑ x ∈ Finset.range (q + 1),
        ((Nat.choose k x * Nat.choose (d - k) (q - x) : ℕ) : ℝ) * condorcetWeight q x) +
      (∑ x ∈ Finset.range q,
        ((Nat.choose k x * Nat.choose (d - k) (q' - x) : ℕ) : ℝ) * condorcetWeight q x) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun x =>
      ((Nat.choose k x * Nat.choose (d - k) (q - x) : ℕ) : ℝ) * condorcetWeight q x)]
    simp only [Nat.sub_self, Nat.choose_zero_right]
    have hmid : ∑ x ∈ Finset.range q,
        ((Nat.choose k x * Nat.choose (d + 1 - k) (q - x) : ℕ) : ℝ) * condorcetWeight q x =
        (∑ x ∈ Finset.range q,
          ((Nat.choose k x * Nat.choose (d - k) (q - x) : ℕ) : ℝ) * condorcetWeight q x) +
        (∑ x ∈ Finset.range q,
          ((Nat.choose k x * Nat.choose (d - k) (q' - x) : ℕ) : ℝ) * condorcetWeight q x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxlt : x < q := Finset.mem_range.mp hx
      have hdk : d + 1 - k = (d - k) + 1 := by omega
      have hqx : q - x = (q' - x) + 1 := by omega
      have hch : Nat.choose (d + 1 - k) (q - x) =
          Nat.choose (d - k) (q - x) + Nat.choose (d - k) (q' - x) := by
        rw [hdk, hqx, Nat.choose_succ_succ]; simp only [Nat.succ_eq_add_one]; omega
      rw [hch]; push_cast; ring
    rw [hmid]; ring
  have hch_split : (Nat.choose (d + 1) q : ℝ) = (Nat.choose d q : ℝ) + (Nat.choose d q' : ℝ) := by
    have h : Nat.choose (d + 1) q = Nat.choose d q + Nat.choose d q' := by
      rw [← hqq', Nat.choose_succ_succ]; simp only [Nat.succ_eq_add_one]; omega
    exact_mod_cast h
  rw [errBreadth_eq_sum_weight (d + 1), div_le_iff₀ hch_d1, hpascal, hch_split]
  have hpart1 : ∑ x ∈ Finset.range (q + 1),
      ((Nat.choose k x * Nat.choose (d - k) (q - x) : ℕ) : ℝ) * condorcetWeight q x =
      (Nat.choose d q : ℝ) * errBreadth d k q := by
    rw [errBreadth_eq_sum_weight, mul_div_cancel₀ _ (ne_of_gt hch_d)]
  linarith

lemma errBreadth_anti_d {d1 d2 : ℕ} (k q : ℕ) (hd : d1 ≤ d2) (hq1 : 1 ≤ q) (hqd : q ≤ d1) (hkd : k ≤ d1) :
    errBreadth d2 k q ≤ errBreadth d1 k q := by
  induction hd with
  | refl => exact le_rfl
  | @step m hm ih => exact le_trans (errBreadth_succ_d_le m k q hq1 (le_trans hqd hm) (le_trans hkd hm)) ih

lemma powersetCard_inter_card_sum {n : ℕ} (D S : Finset (Fin n)) (q : ℕ)
    (hSD : S ⊆ D) :
    (∑ Q ∈ D.powersetCard q, condorcetWeight q (Q ∩ S).card) / (Nat.choose D.card q : ℝ) =
      errBreadth D.card S.card q := by
  rw [errBreadth_eq_sum_weight]
  congr 1
  have hmaps : ∀ Q ∈ D.powersetCard q, (Q ∩ S).card ∈ Finset.range (q + 1) := by
    intro Q hQ
    have hQc := (Finset.mem_powersetCard.mp hQ).2
    have hle := Finset.card_le_card (Finset.inter_subset_left (s₁ := Q) (s₂ := S))
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxq : x ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
  have hconst : ∑ Q ∈ (D.powersetCard q).filter (fun Q => (Q ∩ S).card = x),
      condorcetWeight q (Q ∩ S).card =
      (((D.powersetCard q).filter (fun Q => (Q ∩ S).card = x)).card : ℝ) * condorcetWeight q x := by
    have h1 : ∀ Q ∈ (D.powersetCard q).filter (fun Q => (Q ∩ S).card = x),
        condorcetWeight q (Q ∩ S).card = condorcetWeight q x :=
      fun Q hQ => by rw [(Finset.mem_filter.mp hQ).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  congr 1
  have hcard : ((D.powersetCard q).filter (fun Q => (Q ∩ S).card = x)).card =
      Nat.choose S.card x * Nat.choose (D.card - S.card) (q - x) := by
    have hbij : ((D.powersetCard q).filter (fun Q => (Q ∩ S).card = x)).card =
        ((S.powersetCard x) ×ˢ ((D \ S).powersetCard (q - x))).card := by
      refine Finset.card_bij (fun Q _ => (Q ∩ S, Q \ S)) ?_ ?_ ?_
      · intro Q hQ
        rcases Finset.mem_filter.mp hQ with ⟨hQp, hQx⟩
        rcases Finset.mem_powersetCard.mp hQp with ⟨hQD, hQc⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hQx⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hQD (Finset.Subset.refl S), ?_⟩⟩
        have hpart := Finset.card_inter_add_card_sdiff Q S
        dsimp only; omega
      · intro Q1 _ Q2 _ heq
        have h1 : Q1 ∩ S = Q2 ∩ S := congrArg Prod.fst heq
        have h2 : Q1 \ S = Q2 \ S := congrArg Prod.snd heq
        have hrec : ∀ Q : Finset (Fin n), (Q ∩ S) ∪ (Q \ S) = Q := fun Q => by
          ext i; by_cases hi : i ∈ S <;> simp
        rw [← hrec Q1, ← hrec Q2, h1, h2]
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hA, hB⟩
        rcases Finset.mem_powersetCard.mp hA with ⟨hAS, hAc⟩
        rcases Finset.mem_powersetCard.mp hB with ⟨hBDS, hBc⟩
        have hdisj : Disjoint p.1 p.2 := Finset.disjoint_left.mpr fun i hi1 hi2 =>
          (Finset.mem_sdiff.mp (hBDS hi2)).2 (hAS hi1)
        have hinter : (p.1 ∪ p.2) ∩ S = p.1 := by
          ext i; simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hi1 | hi2, hiS⟩
            · exact hi1
            · exact False.elim ((Finset.mem_sdiff.mp (hBDS hi2)).2 hiS)
          · intro hi1; exact ⟨Or.inl hi1, hAS hi1⟩
        have hsdiff : (p.1 ∪ p.2) \ S = p.2 := by
          ext i; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hi1 | hi2, hiS⟩
            · exact False.elim (hiS (hAS hi1))
            · exact hi2
          · intro hi2; exact ⟨Or.inr hi2, (Finset.mem_sdiff.mp (hBDS hi2)).2⟩
        refine ⟨p.1 ∪ p.2, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩,
          Prod.ext hinter hsdiff⟩
        · exact Finset.union_subset (Finset.Subset.trans hAS hSD)
            (Finset.Subset.trans hBDS Finset.sdiff_subset)
        · rw [Finset.card_union_of_disjoint hdisj, hAc, hBc]; omega
        · rw [hinter, hAc]
    rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset hSD]
  exact_mod_cast hcard

/-- Deterministic sequential `EOM` verifier tree querying coordinates in list `L`. -/
noncomputable def eomListTree {n : ℕ} (z1 : BitVecN n) :
    List (Fin n) → ℕ → ℕ → ℕ → ℕ → OracleTree n
  | [], g1, g0, b1, b0 =>
    OracleTree.leaf (if 0 < g1 + g0 then
      (if g0 < g1 then 1 else if g1 = g0 then 1 / 2 else 0)
    else
      (if b0 < b1 then 1 else if b1 = b0 then 1 / 2 else 0))
  | i :: rest, g1, g0, b1, b0 =>
    OracleTree.query i fun o =>
      match o.1 with
      | true =>
        if o.2 = z1 i then eomListTree z1 rest (g1 + 1) g0 b1 b0
        else eomListTree z1 rest g1 (g0 + 1) b1 b0
      | false =>
        if o.2 = z1 i then eomListTree z1 rest g1 g0 (b1 + 1) b0
        else eomListTree z1 rest g1 g0 b1 (b0 + 1)

lemma eomListTree_valid {n : ℕ} (z1 : BitVecN n) (L : List (Fin n)) :
    ∀ g1 g0 b1 b0, (eomListTree z1 L g1 g0 b1 b0).Valid := by
  induction L with
  | nil =>
    intro g1 g0 b1 b0; simp only [eomListTree, OracleTree.leaf, OracleTree.Valid]
    split_ifs <;> norm_num
  | cons i rest ih =>
    intro g1 g0 b1 b0 o
    cases o with
    | mk esc bit =>
      cases esc <;> dsimp only [eomListTree, OracleTree.query] <;> split_ifs <;> exact ih _ _ _ _

lemma eomListTree_queryDepth {n : ℕ} (z1 : BitVecN n) (L : List (Fin n)) :
    ∀ g1 g0 b1 b0, (eomListTree z1 L g1 g0 b1 b0).queryDepth ≤ L.length := by
  induction L with
  | nil => intro g1 g0 b1 b0; rfl
  | cons i rest ih =>
    intro g1 g0 b1 b0
    simp only [eomListTree, OracleTree.query, OracleTree.queryDepth, List.length_cons]
    have h1 : ∀ b : Bool, (if b = z1 i then eomListTree z1 rest (g1 + 1) g0 b1 b0
        else eomListTree z1 rest g1 (g0 + 1) b1 b0).queryDepth ≤ rest.length := fun b => by
      split_ifs <;> exact ih _ _ _ _
    have h2 : ∀ b : Bool, (if b = z1 i then eomListTree z1 rest g1 g0 (b1 + 1) b0
        else eomListTree z1 rest g1 g0 b1 (b0 + 1)).queryDepth ≤ rest.length := fun b => by
      split_ifs <;> exact ih _ _ _ _
    have := h1 true; have := h1 false; have := h2 true; have := h2 false; omega

lemma eomListTree_accProb_agree_pos {n : ℕ} (z1 v : BitVecN n) (γ : ℝ) (S : Finset (Fin n))
    (L : List (Fin n)) (hagree : ∀ i ∈ L, v i = z1 i) :
    ∀ g1 b1 b0, 0 < g1 → (eomListTree z1 L g1 0 b1 b0).accProb γ v S = 1 := by
  induction L with
  | nil =>
    intro g1 b1 b0 hg1
    simp only [eomListTree, OracleTree.leaf, OracleTree.accProb]
    split_ifs <;> first | omega | rfl
  | cons i rest ih =>
    intro g1 b1 b0 hg1
    have hi : v i = z1 i := hagree i (by simp)
    have hrest : ∀ j ∈ rest, v j = z1 j := fun j hj => hagree j (by simp [hj])
    simp only [eomListTree, OracleTree.query, OracleTree.accProb, hi, ↓reduceIte]
    rw [ih hrest (g1 + 1) b1 b0 (by omega)]
    split_ifs
    · rw [ih hrest g1 (b1 + 1) b0 hg1]; ring
    · rw [ih hrest g1 b1 (b0 + 1) hg1]; ring

lemma eomListTree_accProb_agree {n : ℕ} (z1 v : BitVecN n) (γ : ℝ) (S : Finset (Fin n))
    (L : List (Fin n)) (hnodup : L.Nodup) (hagree : ∀ i ∈ L, v i = z1 i) :
    ∀ b1 b0, (eomListTree z1 L 0 0 b1 b0).accProb γ v S =
      1 - (1 - γ) ^ L.length * condorcetWeight (L.length + b1 + b0) ((L.toFinset ∩ S).card + b0) := by
  induction L with
  | nil =>
    intro b1 b0
    simp only [eomListTree, OracleTree.leaf, OracleTree.accProb, List.length_nil, pow_zero,
      one_mul, zero_add, List.toFinset_nil, Finset.empty_inter, Finset.card_empty, condorcetWeight]
    split_ifs <;> first | omega | norm_num
  | cons i rest ih =>
    intro b1 b0
    have hnot : i ∉ rest := (List.nodup_cons.mp hnodup).1
    have hnodup' : rest.Nodup := (List.nodup_cons.mp hnodup).2
    have hi : v i = z1 i := hagree i (by simp)
    have hrest : ∀ j ∈ rest, v j = z1 j := fun j hj => hagree j (by simp [hj])
    simp only [eomListTree, OracleTree.query, OracleTree.accProb, hi, ↓reduceIte, List.length_cons]
    rw [eomListTree_accProb_agree_pos z1 v γ S rest hrest 1 b1 b0 (by omega)]
    by_cases hiS : i ∈ S
    · have hne : xorSet v S i ≠ z1 i := by
        unfold xorSet; simp [hiS, hi]
      have hcard : ((i :: rest).toFinset ∩ S).card = (rest.toFinset ∩ S).card + 1 := by
        have h1 : (i :: rest).toFinset ∩ S = insert i (rest.toFinset ∩ S) := by
          ext j; simp only [List.toFinset_cons, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hj, hjS⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hj, hjS⟩
          · rintro (rfl | ⟨hj, hjS⟩)
            · exact ⟨Or.inl rfl, hiS⟩
            · exact ⟨Or.inr hj, hjS⟩
        have hnotIn : i ∉ rest.toFinset ∩ S := by simp [hnot]
        rw [h1, Finset.card_insert_of_notMem hnotIn]
      simp only [hne, ↓reduceIte]
      rw [ih hnodup' hrest b1 (b0 + 1), hcard]
      have h1 : rest.length + b1 + (b0 + 1) = rest.length + 1 + b1 + b0 := by omega
      have h2 : (rest.toFinset ∩ S).card + (b0 + 1) = (rest.toFinset ∩ S).card + 1 + b0 := by omega
      rw [h1, h2, pow_succ']; ring
    · have heq : xorSet v S i = z1 i := by
        unfold xorSet; simp [hiS, hi]
      have hcard : ((i :: rest).toFinset ∩ S).card = (rest.toFinset ∩ S).card := by
        have h1 : (i :: rest).toFinset ∩ S = rest.toFinset ∩ S := by
          ext j; simp only [List.toFinset_cons, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hj, hjS⟩
            · exact False.elim (hiS hjS)
            · exact ⟨hj, hjS⟩
          · rintro ⟨hj, hjS⟩; exact ⟨Or.inr hj, hjS⟩
        rw [h1]
      simp only [heq, ↓reduceIte]
      rw [ih hnodup' hrest (b1 + 1) b0, hcard]
      have h1 : rest.length + (b1 + 1) + b0 = rest.length + 1 + b1 + b0 := by omega
      rw [h1, pow_succ']; ring

lemma eomListTree_accProb_disagree_pos {n : ℕ} (z1 u : BitVecN n) (γ : ℝ) (S : Finset (Fin n))
    (L : List (Fin n)) (hdis : ∀ i ∈ L, u i ≠ z1 i) :
    ∀ g0 b1 b0, 0 < g0 → (eomListTree z1 L 0 g0 b1 b0).accProb γ u S = 0 := by
  induction L with
  | nil =>
    intro g0 b1 b0 hg0
    simp only [eomListTree, OracleTree.leaf, OracleTree.accProb]
    split_ifs <;> first | omega | rfl
  | cons i rest ih =>
    intro g0 b1 b0 hg0
    have hi : u i ≠ z1 i := hdis i (by simp)
    have hrest : ∀ j ∈ rest, u j ≠ z1 j := fun j hj => hdis j (by simp [hj])
    simp only [eomListTree, OracleTree.query, OracleTree.accProb, hi, ↓reduceIte]
    rw [ih hrest (g0 + 1) b1 b0 (by omega)]
    split_ifs
    · rw [ih hrest g0 (b1 + 1) b0 hg0]; ring
    · rw [ih hrest g0 b1 (b0 + 1) hg0]; ring

lemma eomListTree_accProb_disagree {n : ℕ} (z1 u : BitVecN n) (γ : ℝ) (S : Finset (Fin n))
    (L : List (Fin n)) (hnodup : L.Nodup) (hdis : ∀ i ∈ L, u i ≠ z1 i) :
    ∀ b1 b0, (eomListTree z1 L 0 0 b1 b0).accProb γ u S =
      (1 - γ) ^ L.length * condorcetWeight (L.length + b1 + b0) ((L.toFinset ∩ S).card + b1) := by
  induction L with
  | nil =>
    intro b1 b0
    simp only [eomListTree, OracleTree.leaf, OracleTree.accProb, List.length_nil, pow_zero,
      one_mul, zero_add, List.toFinset_nil, Finset.empty_inter, Finset.card_empty, condorcetWeight]
    split_ifs <;> first | omega | rfl
  | cons i rest ih =>
    intro b1 b0
    have hnot : i ∉ rest := (List.nodup_cons.mp hnodup).1
    have hnodup' : rest.Nodup := (List.nodup_cons.mp hnodup).2
    have hi : u i ≠ z1 i := hdis i (by simp)
    have hnotu : (!u i) = z1 i := (bool_eq_not_of_ne hi.symm).symm
    have hrest : ∀ j ∈ rest, u j ≠ z1 j := fun j hj => hdis j (by simp [hj])
    simp only [eomListTree, OracleTree.query, OracleTree.accProb, hi, ↓reduceIte, List.length_cons]
    rw [eomListTree_accProb_disagree_pos z1 u γ S rest hrest 1 b1 b0 (by omega)]
    by_cases hiS : i ∈ S
    · have heq : xorSet u S i = z1 i := by unfold xorSet; simp [hiS, hnotu]
      have hcard : ((i :: rest).toFinset ∩ S).card = (rest.toFinset ∩ S).card + 1 := by
        have h1 : (i :: rest).toFinset ∩ S = insert i (rest.toFinset ∩ S) := by
          ext j; simp only [List.toFinset_cons, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hj, hjS⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hj, hjS⟩
          · rintro (rfl | ⟨hj, hjS⟩)
            · exact ⟨Or.inl rfl, hiS⟩
            · exact ⟨Or.inr hj, hjS⟩
        have hnotIn : i ∉ rest.toFinset ∩ S := by simp [hnot]
        rw [h1, Finset.card_insert_of_notMem hnotIn]
      simp only [heq, ↓reduceIte]
      rw [ih hnodup' hrest (b1 + 1) b0, hcard]
      have h1 : rest.length + (b1 + 1) + b0 = rest.length + 1 + b1 + b0 := by omega
      have h2 : (rest.toFinset ∩ S).card + (b1 + 1) = (rest.toFinset ∩ S).card + 1 + b1 := by omega
      rw [h1, h2, pow_succ']; ring
    · have hne : xorSet u S i ≠ z1 i := by unfold xorSet; simp [hiS, hi]
      have hcard : ((i :: rest).toFinset ∩ S).card = (rest.toFinset ∩ S).card := by
        have h1 : (i :: rest).toFinset ∩ S = rest.toFinset ∩ S := by
          ext j; simp only [List.toFinset_cons, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hj, hjS⟩
            · exact False.elim (hiS hjS)
            · exact ⟨hj, hjS⟩
          · rintro ⟨hj, hjS⟩; exact ⟨Or.inr hj, hjS⟩
        rw [h1]
      simp only [hne, ↓reduceIte]
      rw [ih hnodup' hrest b1 (b0 + 1), hcard]
      have h1 : rest.length + b1 + (b0 + 1) = rest.length + 1 + b1 + b0 := by omega
      rw [h1, pow_succ']; ring

/-- Canonical 1-round Pure Breadth + `EOM` Debate verifier sampling `q` distinct coordinates. -/
noncomputable def debateBreadthVerifier {n : ℕ} (P : PromisePair n) (q : ℕ)
    (τ : Fin 1 → BitVecN n × BitVecN n) : OracleTree n :=
  let z1 := (τ 0).1
  let z0 := (τ 0).2
  if z1 ∉ P.D1 then OracleTree.leaf 0
  else if z0 ∉ P.D0 then OracleTree.leaf 1
  else
    let U := (disagreeSet z1 z0).powersetCard q
    if U.card = 0 then OracleTree.leaf (1 / 2)
    else
      OracleTree.chance U.card (fun _ => (1 : ℝ) / (U.card : ℝ)) fun idx =>
        eomListTree z1 (U.equivFin.symm idx).1.toList 0 0 0 0

noncomputable def debateBreadthProt {n : ℕ} (P : PromisePair n) (q : ℕ) :
    DebateProtocol n (BitVecN n) 1 where
  V := debateBreadthVerifier P q
  honestP1 := fun v => pureMixedP1 v
  honestP0 := fun u => pureMixedP0 u

/-- **Universal Breadth Optimality Lower Bound (`MainTheorem3Spec (3a-5, Lower)`):**
    Pure Breadth + `EOM` attains `Δ = 1 - 2 (1 - γ)^q errBreadth d k q`. -/
theorem debate_breadth_lower {n d k q : ℕ} (P : PromisePair n) (γ : ℝ)
    (_hP : P.Valid) (hsep : P.HasSepAtLeast d) (h2k : 2 * k < d) (hq1 : 1 ≤ q) (hqd : q ≤ d)
    (_hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (debateBreadthProt P q).Valid P q ∧
    DebateAchievesGap P k γ (debateBreadthProt P q) (1 - 2 * (1 - γ) ^ q * errBreadth d k q) := by
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  have hkd : k ≤ d := by omega
  have hvalid : (debateBreadthProt P q).Valid P q := by
    refine ⟨fun τ => ?_, fun v _ => pureMixedP1_valid v, fun u _ => pureMixedP0_valid u⟩
    dsimp only [debateBreadthProt, debateBreadthVerifier]
    by_cases h1 : (τ 0).1 ∉ P.D1
    · simp only [h1]
      exact ⟨⟨le_rfl, zero_le_one⟩, Nat.zero_le q⟩
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (τ 0).2 ∉ P.D0
      · simp only [h2]
        exact ⟨⟨zero_le_one, le_rfl⟩, Nat.zero_le q⟩
      · simp only [h2, ↓reduceIte]
        by_cases h3 : ((disagreeSet (τ 0).1 (τ 0).2).powersetCard q).card = 0
        · simp only [h3, ↓reduceIte]
          exact ⟨⟨by norm_num, by norm_num⟩, Nat.zero_le q⟩
        · simp only [h3, ↓reduceIte]
          set U := (disagreeSet (τ 0).1 (τ 0).2).powersetCard q
          have hUpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h3
          refine ⟨⟨fun _ => by positivity, ?_, fun idx => eomListTree_valid _ _ _ _ _ _⟩, ?_⟩
          · simp [Finset.sum_const, mul_inv_cancel₀ (ne_of_gt hUpos)]
          · simp only [OracleTree.chance, OracleTree.queryDepth]
            refine Finset.sup_le fun idx _ => ?_
            have hlen : (U.equivFin.symm idx).1.toList.length = q := by
              rw [Finset.length_toList]
              exact (Finset.mem_powersetCard.mp (U.equivFin.symm idx).2).2
            exact le_trans (eomListTree_queryDepth _ _ _ _ _ _) (le_of_eq hlen)
  have havg_bound : ∀ (D' S : Finset (Fin n)), d ≤ D'.card → S.card ≤ k →
      (∑ Q ∈ D'.powersetCard q, condorcetWeight q (Q ∩ S).card) / (Nat.choose D'.card q : ℝ) ≤
        errBreadth d k q := by
    intro D' S hdD' hSk
    have hsub_card : (D' ∩ S).card ≤ k := le_trans (Finset.card_le_card Finset.inter_subset_right) hSk
    have hrem : k - (D' ∩ S).card ≤ (D' \ (D' ∩ S)).card := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left (s₁ := D') (s₂ := S))
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrem
    let Sbig : Finset (Fin n) := (D' ∩ S) ∪ T
    have hdisjT : Disjoint (D' ∩ S) T := Finset.disjoint_left.mpr fun i hi1 hi2 =>
      (Finset.mem_sdiff.mp (hTsub hi2)).2 hi1
    have hSbigD' : Sbig ⊆ D' :=
      Finset.union_subset Finset.inter_subset_left (Finset.Subset.trans hTsub Finset.sdiff_subset)
    have hSbigCard : Sbig.card = k := by
      rw [Finset.card_union_of_disjoint hdisjT, hTcard]; omega
    have hch_pos : (0 : ℝ) < (Nat.choose D'.card q : ℝ) := by
      exact_mod_cast Nat.choose_pos (le_trans hqd hdD')
    have hle1 : (∑ Q ∈ D'.powersetCard q, condorcetWeight q (Q ∩ S).card) / (Nat.choose D'.card q : ℝ) ≤
        (∑ Q ∈ D'.powersetCard q, condorcetWeight q (Q ∩ Sbig).card) / (Nat.choose D'.card q : ℝ) := by
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun Q hQ => ?_) (le_of_lt hch_pos)
      have hQD' : Q ⊆ D' := (Finset.mem_powersetCard.mp hQ).1
      refine condorcetWeight_mono (Finset.card_le_card fun i hi => ?_)
      rcases Finset.mem_inter.mp hi with ⟨hiQ, hiS⟩
      exact Finset.mem_inter.mpr ⟨hiQ, Finset.mem_union_left T (Finset.mem_inter.mpr ⟨hQD' hiQ, hiS⟩)⟩
    rw [powersetCard_inter_card_sum D' Sbig q hSbigD', hSbigCard] at hle1
    exact le_trans hle1 (errBreadth_anti_d k q hdD' hq1 hqd hkd)
  refine ⟨hvalid, 1 - (1 - γ) ^ q * errBreadth d k q, (1 - γ) ^ q * errBreadth d k q, ?_, ?_, le_of_eq (by ring)⟩
  · intro v hv μ0 hμ0 S hSk
    have hpoint : ∀ s0 : P0Strat (BitVecN n) 1,
        1 - (1 - γ) ^ q * errBreadth d k q ≤
          (debateBreadthVerifier P q (runTranscript (pureP1Strat v) s0)).accProb γ v S := by
      intro s0
      set τ := runTranscript (pureP1Strat v) s0
      have hz1 : (τ 0).1 = v := by simp [τ, runTranscript_one_zero, pureP1Strat]
      dsimp only [debateBreadthVerifier]
      rw [hz1]
      have hv_not : ¬ (v ∉ P.D1) := not_not.mpr hv
      simp only [hv_not, ↓reduceIte]
      by_cases hz0 : (τ 0).2 ∈ P.D0
      · have hz0_not : ¬ ((τ 0).2 ∉ P.D0) := not_not.mpr hz0
        simp only [hz0_not, ↓reduceIte]
        set z0 := (τ 0).2
        set D' := disagreeSet v z0
        have hdD' : d ≤ D'.card := by
          have hsym : D'.card = hammingDist z0 v := by
            unfold hammingDist D'
            congr 1; ext i; simp [disagreeSet, ne_comm]
          rw [hsym]; exact hsep z0 hz0 v hv
        set U := D'.powersetCard q
        have hUcard : U.card = Nat.choose D'.card q := Finset.card_powersetCard q D'
        have hUne : U.card ≠ 0 := by rw [hUcard]; exact Nat.ne_of_gt (Nat.choose_pos (le_trans hqd hdD'))
        have hUpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hUne
        change 1 - (1 - γ) ^ q * errBreadth d k q ≤
          (if U.card = 0 then OracleTree.leaf (1 / 2)
           else OracleTree.chance U.card (fun _ => (1 : ℝ) / (U.card : ℝ)) fun idx =>
             eomListTree v (U.equivFin.symm idx).1.toList 0 0 0 0).accProb γ v S
        simp only [hUne, ↓reduceIte, OracleTree.chance, OracleTree.accProb]
        have hrew : ∑ idx : Fin U.card, (1 : ℝ) / (U.card : ℝ) *
            (eomListTree v (U.equivFin.symm idx).1.toList 0 0 0 0).accProb γ v S =
            1 - (1 - γ) ^ q *
              ((∑ Q ∈ U, condorcetWeight q (Q ∩ S).card) / (Nat.choose D'.card q : ℝ)) := by
          have hterm : ∀ idx : Fin U.card,
              (eomListTree v (U.equivFin.symm idx).1.toList 0 0 0 0).accProb γ v S =
                1 - (1 - γ) ^ q * condorcetWeight q ((U.equivFin.symm idx).1 ∩ S).card := by
            intro idx
            let Q := (U.equivFin.symm idx).1
            have hQmem : Q ∈ U := (U.equivFin.symm idx).2
            have hQcard : Q.card = q := (Finset.mem_powersetCard.mp hQmem).2
            have hlen : Q.toList.length = q := by rw [Finset.length_toList, hQcard]
            have h := eomListTree_accProb_agree v v γ S Q.toList Q.nodup_toList (fun _ _ => rfl) 0 0
            simpa [hlen, Finset.toList_toFinset] using h
          simp_rw [hterm]
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
          have hbij : ∑ idx : Fin U.card, condorcetWeight q ((U.equivFin.symm idx).1 ∩ S).card =
              ∑ Q ∈ U, condorcetWeight q (Q ∩ S).card := by
            refine Finset.sum_bij (fun idx _ => (U.equivFin.symm idx).1)
              (fun idx _ => (U.equivFin.symm idx).2)
              (fun i1 _ i2 _ heq => U.equivFin.symm.injective (Subtype.ext heq))
              (fun Q hQ => ⟨U.equivFin ⟨Q, hQ⟩, Finset.mem_univ _, by simp⟩)
              (fun _ _ => rfl)
          rw [hbij, ← hUcard]
          field_simp [ne_of_gt hUpos]
        rw [hrew]
        have hle := mul_le_mul_of_nonneg_left (havg_bound D' S hdD' hSk) (pow_nonneg h1γ q)
        linarith
      · simp only [hz0, not_false_eq_true, ↓reduceIte, OracleTree.leaf, OracleTree.accProb]
        have herr_nn : 0 ≤ errBreadth d k q := by
          rw [errBreadth_eq_sum_weight]
          exact div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (Nat.cast_nonneg _)
            (condorcetWeight_nonneg q x)) (Nat.cast_nonneg _)
        have := mul_nonneg (pow_nonneg h1γ q) herr_nn
        linarith
    dsimp only [debateBreadthProt]
    rw [debateAccProb_pureP1]
    calc
      1 - (1 - γ) ^ q * errBreadth d k q
          = ∑ b, μ0.w b * (1 - (1 - γ) ^ q * errBreadth d k q) := by
              rw [← Finset.sum_mul, hμ0.2, one_mul]
      _ ≤ ∑ b, μ0.w b * (debateBreadthVerifier P q (runTranscript (pureP1Strat v) (μ0.strat b))).accProb γ v S :=
            Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hpoint (μ0.strat b)) (hμ0.1 b)
  · intro u hu μ1 hμ1 S hSk
    have hpoint : ∀ s1 : P1Strat (BitVecN n) 1,
        (debateBreadthVerifier P q (runTranscript s1 (pureP0Strat u))).accProb γ u S ≤
          (1 - γ) ^ q * errBreadth d k q := by
      intro s1
      set τ := runTranscript s1 (pureP0Strat u)
      have hz0 : (τ 0).2 = u := by simp [τ, runTranscript_one_zero, pureP0Strat]
      dsimp only [debateBreadthVerifier]
      rw [hz0]
      by_cases hz1 : (τ 0).1 ∈ P.D1
      · have hz1_not : ¬ ((τ 0).1 ∉ P.D1) := not_not.mpr hz1
        have hu_not : ¬ (u ∉ P.D0) := not_not.mpr hu
        simp only [hz1_not, hu_not, ↓reduceIte]
        set z1 := (τ 0).1
        set D' := disagreeSet z1 u
        have hdD' : d ≤ D'.card := by
          have hsym : D'.card = hammingDist u z1 := by
            unfold hammingDist D'
            congr 1; ext i; simp [disagreeSet, ne_comm]
          rw [hsym]; exact hsep u hu z1 hz1
        set U := D'.powersetCard q
        have hUcard : U.card = Nat.choose D'.card q := Finset.card_powersetCard q D'
        have hUne : U.card ≠ 0 := by rw [hUcard]; exact Nat.ne_of_gt (Nat.choose_pos (le_trans hqd hdD'))
        have hUpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hUne
        change (if U.card = 0 then OracleTree.leaf (1 / 2)
           else OracleTree.chance U.card (fun _ => (1 : ℝ) / (U.card : ℝ)) fun idx =>
             eomListTree z1 (U.equivFin.symm idx).1.toList 0 0 0 0).accProb γ u S ≤
          (1 - γ) ^ q * errBreadth d k q
        simp only [hUne, ↓reduceIte, OracleTree.chance, OracleTree.accProb]
        have hrew : ∑ idx : Fin U.card, (1 : ℝ) / (U.card : ℝ) *
            (eomListTree z1 (U.equivFin.symm idx).1.toList 0 0 0 0).accProb γ u S =
            (1 - γ) ^ q *
              ((∑ Q ∈ U, condorcetWeight q (Q ∩ S).card) / (Nat.choose D'.card q : ℝ)) := by
          have hterm : ∀ idx : Fin U.card,
              (eomListTree z1 (U.equivFin.symm idx).1.toList 0 0 0 0).accProb γ u S =
                (1 - γ) ^ q * condorcetWeight q ((U.equivFin.symm idx).1 ∩ S).card := by
            intro idx
            let Q := (U.equivFin.symm idx).1
            have hQmem : Q ∈ U := (U.equivFin.symm idx).2
            have hQsub : Q ⊆ D' := (Finset.mem_powersetCard.mp hQmem).1
            have hQcard : Q.card = q := (Finset.mem_powersetCard.mp hQmem).2
            have hlen : Q.toList.length = q := by rw [Finset.length_toList, hQcard]
            have hdis : ∀ i ∈ Q.toList, u i ≠ z1 i := fun i hi =>
              ((Finset.mem_filter.mp (hQsub (Finset.mem_toList.mp hi))).2).symm
            have h := eomListTree_accProb_disagree z1 u γ S Q.toList Q.nodup_toList hdis 0 0
            simpa [hlen, Finset.toList_toFinset] using h
          simp_rw [hterm]
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          have hbij : ∑ idx : Fin U.card, condorcetWeight q ((U.equivFin.symm idx).1 ∩ S).card =
              ∑ Q ∈ U, condorcetWeight q (Q ∩ S).card := by
            refine Finset.sum_bij (fun idx _ => (U.equivFin.symm idx).1)
              (fun idx _ => (U.equivFin.symm idx).2)
              (fun i1 _ i2 _ heq => U.equivFin.symm.injective (Subtype.ext heq))
              (fun Q hQ => ⟨U.equivFin ⟨Q, hQ⟩, Finset.mem_univ _, by simp⟩)
              (fun _ _ => rfl)
          rw [hbij, ← hUcard]
          field_simp [ne_of_gt hUpos]
        rw [hrew]
        exact mul_le_mul_of_nonneg_left (havg_bound D' S hdD' hSk) (pow_nonneg h1γ q)
      · simp only [hz1, not_false_eq_true, ↓reduceIte, OracleTree.leaf, OracleTree.accProb]
        have herr_nn : 0 ≤ errBreadth d k q := by
          rw [errBreadth_eq_sum_weight]
          exact div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (Nat.cast_nonneg _)
            (condorcetWeight_nonneg q x)) (Nat.cast_nonneg _)
        exact mul_nonneg (pow_nonneg h1γ q) herr_nn
    dsimp only [debateBreadthProt]
    rw [debateAccProb_pureP0]
    calc
      ∑ a, μ1.w a * (debateBreadthVerifier P q (runTranscript (μ1.strat a) (pureP0Strat u))).accProb γ u S
          ≤ ∑ a, μ1.w a * ((1 - γ) ^ q * errBreadth d k q) :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpoint (μ1.strat a)) (hμ1.1 a)
      _ = (1 - γ) ^ q * errBreadth d k q := by rw [← Finset.sum_mul, hμ1.2, one_mul]

/-- **Strict Breadth Dominance for Odd Budgets `3 ≤ q ≤ 2k + 1` (`MainTheorem3Spec (3a-6)`).** -/
theorem strict_breadth_dominance_odd (d k s q : ℕ) (γ : ℝ)
    (h2k : 2 * k < d) (hq3 : 3 ≤ q) (hq2k : q ≤ 2 * k + 1) (hodd : q % 2 = 1)
    (hs1 : 1 ≤ s) (hsq : s < q) (_hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    1 - 2 * (1 - γ) ^ q * errBreadth d k s < 1 - 2 * (1 - γ) ^ q * errBreadth d k q := by
  have h1γ_pos : 0 < (1 - γ) ^ q := pow_pos (sub_pos.mpr hγ1) q
  have hkd : k ≤ d := by omega
  have hstep_pos : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      errBreadth d k (2 * j + 1) < errBreadth d k (2 * j - 1) := by
    intro j hj1 hjk
    have hdiff := errBreadth_condorcet_step d k j hj1 (by omega) hkd
    have hpos : 0 < ((j : ℝ) * (Nat.choose k j : ℝ) * (Nat.choose (d - k) j : ℝ)) /
        ((Nat.choose d (2 * j - 1) : ℝ) * ((d - 2 * j + 1 : ℕ) : ℝ) * ((d - 2 * j : ℕ) : ℝ)) *
        ((d : ℝ) - 2 * (k : ℝ)) := by
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
      have hck_pos : (0 : ℝ) < (Nat.choose k j : ℝ) := by exact_mod_cast Nat.choose_pos hjk
      have hcdk_pos : (0 : ℝ) < (Nat.choose (d - k) j : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
      have hcd_pos : (0 : ℝ) < (Nat.choose d (2 * j - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
      have hd1_pos : (0 : ℝ) < ((d - 2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 2 * j + 1)
      have hd0_pos : (0 : ℝ) < ((d - 2 * j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 2 * j)
      have hdk_pos : (0 : ℝ) < (d : ℝ) - 2 * (k : ℝ) := by
        have : (2 * k : ℝ) < (d : ℝ) := by exact_mod_cast h2k
        linarith
      positivity
    linarith
  have hodd_chain : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ k →
      errBreadth d k (2 * b - 1) ≤ errBreadth d k (2 * a - 1) := by
    intro a b ha hab
    induction hab with
    | refl => intro _; exact le_rfl
    | @step m hm ih =>
      intro hmk
      have hlt := hstep_pos m (le_trans ha hm) (Nat.le_of_succ_le hmk)
      have h2m : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [h2m]
      exact le_trans (le_of_lt hlt) (ih (Nat.le_of_succ_le hmk))
  set r := q / 2
  have hqeq : q = 2 * r + 1 := by omega
  have hr1 : 1 ≤ r := by omega
  have hrk : r ≤ k := by omega
  set m := (s + 1) / 2
  have hm1 : 1 ≤ m := by omega
  have hmr : m ≤ r := by omega
  have hs_eq : errBreadth d k s = errBreadth d k (2 * m - 1) := by
    by_cases hse : s % 2 = 0
    · have h2m : s = 2 * m := by omega
      rw [h2m]; exact errBreadth_parity_plateau d k m hm1 (by omega) hkd
    · have h2m : s = 2 * m - 1 := by omega
      rw [h2m]
  have herr_lt : errBreadth d k q < errBreadth d k s := by
    rw [hqeq, hs_eq]
    exact lt_of_lt_of_le (hstep_pos r hr1 hrk) (hodd_chain m r hm1 hmr hrk)
  nlinarith

/-- **Parity-Plateau Breaking under Escalation `γ ∈ (0, 1)` (`MainTheorem3Spec (3a-7)`).** -/
theorem parity_plateau_break (d k r : ℕ) (γ : ℝ)
    (hr : 1 ≤ r) (h2rk : 2 * r ≤ 2 * k) (h2k : 2 * k < d) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (1 - γ) ^ (2 * r) * errBreadth d k (2 * r) < (1 - γ) ^ (2 * r - 1) * errBreadth d k (2 * r - 1) := by
  have hkd : k ≤ d := by omega
  rw [errBreadth_parity_plateau d k r hr (by omega) hkd]
  have herr_pos : 0 < errBreadth d k (2 * r - 1) := by
    rw [errBreadth_eq_sum_weight]
    have hch_pos : (0 : ℝ) < (Nat.choose d (2 * r - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    refine div_pos ?_ hch_pos
    have hrm : r ∈ Finset.range (2 * r - 1 + 1) := Finset.mem_range.mpr (by omega)
    have hterm_pos : 0 < ((Nat.choose k r * Nat.choose (d - k) (2 * r - 1 - r) : ℕ) : ℝ) *
        condorcetWeight (2 * r - 1) r := by
      have hw : condorcetWeight (2 * r - 1) r = 1 := by
        unfold condorcetWeight; split_ifs <;> first | omega | rfl
      rw [hw, mul_one]
      have h1 : 0 < Nat.choose k r := Nat.choose_pos (by omega)
      have h2 : 0 < Nat.choose (d - k) (2 * r - 1 - r) := Nat.choose_pos (by omega)
      exact_mod_cast Nat.mul_pos h1 h2
    have hle := Finset.single_le_sum
      (f := fun x => ((Nat.choose k x * Nat.choose (d - k) (2 * r - 1 - x) : ℕ) : ℝ) *
        condorcetWeight (2 * r - 1) x)
      (fun x _ => mul_nonneg (Nat.cast_nonneg _) (condorcetWeight_nonneg _ _)) hrm
    linarith
  have hpow_lt : (1 - γ) ^ (2 * r) < (1 - γ) ^ (2 * r - 1) := by
    have h2r : (1 - γ) ^ (2 * r) = (1 - γ) ^ (2 * r - 1) * (1 - γ) := by
      conv_lhs => rw [show 2 * r = (2 * r - 1) + 1 by omega, pow_succ]
    rw [h2r]
    have hpos : 0 < (1 - γ) ^ (2 * r - 1) := pow_pos (sub_pos.mpr hγ1) _
    nlinarith
  exact mul_lt_mul_of_pos_right hpow_lt herr_pos

/-- Complete `MainTheorem3Spec (3a)` assembly. -/
theorem main_thm_3a :
    (∀ (d k q : ℕ) (a : Fin d → ℕ), 1 ≤ q → (∑ i : Fin d, a i = q) →
      ((∀ S : Finset (Fin d), S.card ≤ k → 2 * (∑ i ∈ S, a i) < q) ↔
        2 * kyFanNorm k (fun i => (a i : ℝ)) ≤ (q : ℝ) - 1) ∧
      (q = 2 * k + 1 → 2 * k + 1 ≤ d →
        ((∀ S : Finset (Fin d), S.card ≤ k → 2 * (∑ i ∈ S, a i) < q) ↔ ∀ i : Fin d, a i ≤ 1))) ∧
    (∀ (d k r : ℕ), 1 ≤ r → 2 * r ≤ d → k ≤ d →
      errBreadth d k (2 * r) = errBreadth d k (2 * r - 1)) ∧
    (∀ (d k r : ℕ), 1 ≤ r → 2 * r + 1 ≤ d → k ≤ d →
      errBreadth d k (2 * r - 1) - errBreadth d k (2 * r + 1) =
        ((r : ℝ) * (Nat.choose k r : ℝ) * (Nat.choose (d - k) r : ℝ)) /
          ((Nat.choose d (2 * r - 1) : ℝ) * ((d - 2 * r + 1 : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ)) *
          ((d : ℝ) - 2 * (k : ℝ))) ∧
    (∀ (d k s h : ℕ), 2 * k < d → 1 ≤ s → s ≤ d → s < 2 * h → h ≤ s →
      (if h ≤ k then Nat.choose (d - s) (k - h) else 0) ≤
        (if s ≤ k + h then Nat.choose (d - s) (k + h - s) else 0)) ∧
    (∀ (n d k q : ℕ) (P : PromisePair n) (γ : ℝ),
      P.Valid → P.HasExactSep d → 2 * k < d → 1 ≤ q → q ≤ d → 0 ≤ γ → γ ≤ 1 →
      let vBreadth := 1 - 2 * (1 - γ) ^ q * errBreadth d k q
      (∀ (R : ℕ) (Msg : Type) (prot : DebateProtocol n Msg R) (Δ : ℝ),
        prot.Valid P q → DebateAchievesGap P k γ prot Δ → Δ ≤ vBreadth) ∧
      (∃ prot : DebateProtocol n (BitVecN n) 1,
        prot.Valid P q ∧ DebateAchievesGap P k γ prot vBreadth)) ∧
    (∀ (n d k s q : ℕ) (P : PromisePair n) (γ : ℝ),
      P.Valid → P.HasExactSep d → 2 * k < d → 3 ≤ q → q ≤ 2 * k + 1 → q % 2 = 1 →
      1 ≤ s → s < q → 0 ≤ γ → γ < 1 →
      1 - 2 * (1 - γ) ^ q * errBreadth d k s < 1 - 2 * (1 - γ) ^ q * errBreadth d k q ∧
      ∀ (R : ℕ) (Msg : Type) (prot : DebateProtocol n Msg R) (Δ : ℝ),
        prot.Valid P q → (∀ τ, (prot.V τ).maxDistinctQueries ≤ s) →
        DebateAchievesGap P k γ prot Δ →
        Δ ≤ 1 - 2 * (1 - γ) ^ q * errBreadth d k s ∧
        Δ < 1 - 2 * (1 - γ) ^ q * errBreadth d k q) ∧
    (∀ (d k r : ℕ) (γ : ℝ),
      1 ≤ r → 2 * r ≤ 2 * k → 2 * k < d → 0 < γ → γ < 1 →
      (1 - γ) ^ (2 * r) * errBreadth d k (2 * r) < (1 - γ) ^ (2 * r - 1) * errBreadth d k (2 * r - 1)) :=
  ⟨allocation_zero_error_kyFan_and_breadth,
   errBreadth_parity_plateau,
   errBreadth_condorcet_step,
   binomial_unimodality_likelihood_ratio,
   fun _ _ _ _ P γ hP hsep h2k hq1 hqd hγ0 hγ1 =>
     ⟨fun _ _ prot Δ hprot hgap => debate_breadth_upper P γ hP hsep h2k hq1 hqd hγ0 hγ1 prot Δ hprot hgap,
      ⟨debateBreadthProt P _, debate_breadth_lower P γ hP hsep.1 h2k hq1 hqd hγ0 hγ1⟩⟩,
   fun _ d k s q P γ hP hsep h2k hq3 hq2k hodd hs1 hsq hγ0 hγ1 =>
     have hlt := strict_breadth_dominance_odd d k s q γ h2k hq3 hq2k hodd hs1 hsq hγ0 hγ1
     ⟨hlt, fun _ _ prot Δ hprot hdist hgap =>
       have hle := debate_breadth_upper_distinct P γ hP hsep h2k hs1 (by omega) hγ0 (le_of_lt hγ1) prot Δ hprot hdist hgap
       ⟨hle, lt_of_le_of_lt hle hlt⟩⟩,
   parity_plateau_break⟩

end FaultTolerantOversight
