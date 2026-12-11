module

public import FaultTolerantOversight.Statement
public import FaultTolerantOversight.SycophancyPhase
import Mathlib.Tactic

/-!
# Fault-Tolerant Scalable Oversight (`FT-OVERSIGHT`)
## Module 5: Universal `k ≥ 2` Anti-Bang-Bang Reversal & Exact `k = 2` 3-Subregime Nash Equilibrium (`FaultTolerantOversight/SycophancyK2.lean`)

Establishes `MainTheorem2Spec (2c)`:
1. Universal `k ≥ 2` Anti-Bang-Bang structural reversal: for every `k ≥ 2, d ≥ 2k + 1, 1 ≤ t < k,
   γ ∈ (0, 1)`, intermediate overlap `t` strictly exploits the extremal `{H, F}` mixture by the exact
   factor `1 + 2t(k - t) / (k(d + k - 2t)) > 1`.
2. Exact closed-form evaluation of all 9 entries of the `k = 2` symmetric game matrix `M^{(1)}_{j,t}`.
3. Complete 3-subregime exact rational minimax equilibrium for `k = 2, ∀ d ≥ 5, ∀ γ ∈ (0, 1)`:
   - Subregime A (`0 < γ ≤ 1/d`): Honesty Extinction (`p_0^* = 0`).
   - Subregime B (`1/d < γ < d/(d + 1)`): Full-Support Partial Sycophancy (`p_0^*, p_1^*, p_2^* > 0`).
   - Subregime C (`d/(d + 1) ≤ γ < 1`): High-Escalation Bang-Bang Re-Entry (`p_1^* = 0`).
   with `lExt d 2 γ < k2LossStar d γ` strictly throughout `(0, 1)`.
-/

@[expose] public section

namespace FaultTolerantOversight

open Finset

/-! ### 1. Universal `k ≥ 2` Anti-Bang-Bang Structural Reversal -/

lemma eomSymMatrix_one_row0 {d k t : ℕ} (hd : 2 * k + 1 ≤ d) (ht : t ≤ k) (γ : ℝ) :
    eomSymMatrix d k 1 γ 0 t = (1 - γ) * (t : ℝ) / (d : ℝ) := by
  rw [eomSymMatrix_row0_eq, eomCellLoss_one (by omega) γ]
  have hsum : d - t + t + 0 = d := by omega
  rw [hsum]; push_cast; ring

lemma eomSymMatrix_one_rowk {d k t : ℕ} (hd : 2 * k + 1 ≤ d) (ht : t ≤ k) (γ : ℝ) :
    eomSymMatrix d k 1 γ k t = γ * ((k - t : ℕ) : ℝ) / ((d + k - 2 * t : ℕ) : ℝ) := by
  rw [eomSymMatrix_one_eq hd le_rfl ht γ]
  have hmin : min k t = t := min_eq_right ht
  rw [hmin, Finset.sum_range_succ]
  have hprev : ∑ r ∈ Finset.range t,
      ((Nat.choose t r * Nat.choose (k - t) (k - r) : ℕ) : ℝ) / (Nat.choose k k : ℝ) *
        (((1 - γ) * ((t - r : ℕ) : ℝ) + γ * ((k - r : ℕ) : ℝ)) / ((d + k - 2 * r : ℕ) : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    have hlt : r < t := Finset.mem_range.mp hr
    have hch0 : Nat.choose (k - t) (k - r) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hch0]; simp
  rw [hprev, zero_add]
  simp only [Nat.choose_self, mul_one, Nat.cast_one, div_one, one_mul, Nat.sub_self, Nat.cast_zero,
    mul_zero, zero_add]

/-- Universal `k ≥ 2` Anti-Bang-Bang structural reversal (`MainTheorem2Spec (2c-1)`). -/
theorem eom_anti_bang_bang {d k t : ℕ} {γ : ℝ}
    (hk : 2 ≤ k) (hd : 2 * k + 1 ≤ d) (ht1 : 1 ≤ t) (htk : t < k)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let pH := γ * (d : ℝ) / (γ * (d : ℝ) + (1 - γ) * ((d : ℝ) + (k : ℝ)))
    pH * eomSymMatrix d k 1 γ 0 t + (1 - pH) * eomSymMatrix d k 1 γ k t =
      lExt d k γ * (1 + 2 * (t : ℝ) * ((k - t : ℕ) : ℝ) / ((k : ℝ) * ((d + k - 2 * t : ℕ) : ℝ))) ∧
    lExt d k γ < pH * eomSymMatrix d k 1 γ 0 t + (1 - pH) * eomSymMatrix d k 1 γ k t := by
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have htPos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  have hktPos : (0 : ℝ) < ((k - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - t)
  have hgapPos : (0 : ℝ) < ((d + k - 2 * t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d + k - 2 * t)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  set den : ℝ := γ * (d : ℝ) + (1 - γ) * ((d : ℝ) + (k : ℝ))
  have hdenPos : 0 < den := by dsimp [den]; positivity
  have hktCast : ((k - t : ℕ) : ℝ) = (k : ℝ) - (t : ℝ) := Nat.cast_sub (le_of_lt htk)
  have hgapCast : ((d + k - 2 * t : ℕ) : ℝ) = (d : ℝ) + (k : ℝ) - 2 * (t : ℝ) := by
    have h1 := Nat.cast_sub (R := ℝ) (by omega : 2 * t ≤ d + k)
    push_cast at h1; exact h1
  have hEq : (γ * (d : ℝ) / den) * eomSymMatrix d k 1 γ 0 t +
      (1 - γ * (d : ℝ) / den) * eomSymMatrix d k 1 γ k t =
      lExt d k γ * (1 + 2 * (t : ℝ) * ((k - t : ℕ) : ℝ) / ((k : ℝ) * ((d + k - 2 * t : ℕ) : ℝ))) := by
    rw [eomSymMatrix_one_row0 hd (le_of_lt htk) γ, eomSymMatrix_one_rowk hd (le_of_lt htk) γ]
    unfold lExt
    change (γ * (d : ℝ) / den) * ((1 - γ) * (t : ℝ) / (d : ℝ)) +
      (1 - γ * (d : ℝ) / den) * (γ * ((k - t : ℕ) : ℝ) / ((d + k - 2 * t : ℕ) : ℝ)) =
      γ * (1 - γ) * (k : ℝ) / den *
        (1 + 2 * (t : ℝ) * ((k - t : ℕ) : ℝ) / ((k : ℝ) * ((d + k - 2 * t : ℕ) : ℝ)))
    have hdenDef : den = γ * (d : ℝ) + (1 - γ) * ((d : ℝ) + (k : ℝ)) := rfl
    field_simp [ne_of_gt hdenPos, ne_of_gt hdPos, ne_of_gt hkPos, ne_of_gt hgapPos]
    rw [hdenDef, hktCast, hgapCast]; ring
  refine ⟨hEq, ?_⟩
  rw [hEq]
  have hlPos : 0 < lExt d k γ := by unfold lExt; exact div_pos (by positivity) hdenPos
  have hfac : 0 < 2 * (t : ℝ) * ((k - t : ℕ) : ℝ) / ((k : ℝ) * ((d + k - 2 * t : ℕ) : ℝ)) := by positivity
  nlinarith

/-! ### 2. Exact `k = 2` Matrix Entries & Subregime A (`0 < γ ≤ 1 / d`, Honesty Extinction) -/

lemma k2_mat_entries {d : ℕ} (hd : 5 ≤ d) (γ : ℝ) :
    eomSymMatrix d 2 1 γ 0 0 = 0 ∧
    eomSymMatrix d 2 1 γ 0 1 = (1 - γ) / (d : ℝ) ∧
    eomSymMatrix d 2 1 γ 0 2 = 2 * (1 - γ) / (d : ℝ) ∧
    eomSymMatrix d 2 1 γ 1 0 = γ / ((d : ℝ) + 1) ∧
    eomSymMatrix d 2 1 γ 1 1 = 1 / (2 * ((d : ℝ) + 1)) ∧
    eomSymMatrix d 2 1 γ 1 2 = (1 - γ) / ((d : ℝ) - 1) ∧
    eomSymMatrix d 2 1 γ 2 0 = 2 * γ / ((d : ℝ) + 2) ∧
    eomSymMatrix d 2 1 γ 2 1 = γ / (d : ℝ) ∧
    eomSymMatrix d 2 1 γ 2 2 = 0 := by
  have hd2 : 2 * 2 + 1 ≤ d := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eomSymMatrix_one_col0 hd2 (by omega) γ]; simp
  · rw [eomSymMatrix_one_row0 hd2 (by omega) γ]; push_cast; ring
  · rw [eomSymMatrix_one_row0 hd2 (by omega) γ]; push_cast; ring
  · rw [eomSymMatrix_one_col0 hd2 (by omega) γ]; push_cast; ring
  · rw [eomSymMatrix_one_eq hd2 (by omega) (by omega) γ]
    have hmin : min 1 1 = 1 := rfl
    rw [hmin]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hc10 : Nat.choose 1 0 = 1 := rfl
    have hc11 : Nat.choose 1 1 = 1 := rfl
    have hc21 : Nat.choose 2 1 = 2 := rfl
    simp only [hc10, hc11, hc21, Nat.sub_zero, Nat.sub_self, mul_zero, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, mul_one, zero_div, add_zero]
    have hd1pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    push_cast
    field_simp [ne_of_gt hd1pos]
    ring
  · rw [eomSymMatrix_one_colk hd2 (by omega) γ]; push_cast; ring
  · rw [eomSymMatrix_one_col0 hd2 (by omega) γ]; push_cast; ring
  · rw [eomSymMatrix_one_rowk hd2 (by omega) γ]
    have h1 : d + 2 - 2 * 1 = d := by omega
    rw [h1]; norm_num
  · rw [eomSymMatrix_one_colk hd2 (by omega) γ]; simp

/-- Helper constructor for explicit 3-coordinate probability vectors on `Fin 3`. -/
def vec3 (a b c : ℝ) : Fin 3 → ℝ
  | 0 => a
  | 1 => b
  | 2 => c

/-- Complementary-slackness helper: any minimax-optimal `p'` puts zero weight on any strictly suboptimal row. -/
lemma minimax_zero_of_strict_row {M : Fin 3 → Fin 3 → ℝ} {L : ℝ} {q p' : Fin 3 → ℝ} {i₀ : Fin 3}
    (hq : IsProbDist q) (hp' : IsProbDist p')
    (hcol : ∀ t : Fin 3, ∑ j : Fin 3, p' j * M j t ≤ L)
    (hrow : ∀ j : Fin 3, L ≤ ∑ t : Fin 3, M j t * q t)
    (hstrict : L < ∑ t : Fin 3, M i₀ t * q t) : p' i₀ = 0 := by
  have h1 : ∑ j : Fin 3, p' j * (∑ t : Fin 3, M j t * q t) ≤ L := by
    calc
      ∑ j : Fin 3, p' j * (∑ t : Fin 3, M j t * q t)
          = ∑ t : Fin 3, (∑ j : Fin 3, p' j * M j t) * q t := by
              simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
              exact Finset.sum_comm
      _ ≤ ∑ t : Fin 3, L * q t :=
            Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hcol t) (hq.1 t)
      _ = L := by rw [← Finset.mul_sum, hq.2, mul_one]
  by_contra hne
  have hpos : 0 < p' i₀ := lt_of_le_of_ne (hp'.1 i₀) (Ne.symm hne)
  have hlt : ∑ j : Fin 3, p' j * L < ∑ j : Fin 3, p' j * (∑ t : Fin 3, M j t * q t) :=
    Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hrow j) (hp'.1 j))
      ⟨i₀, Finset.mem_univ _, mul_lt_mul_of_pos_left hstrict hpos⟩
  rw [← Finset.sum_mul, hp'.2, one_mul] at hlt
  linarith

/-- Subregime A (`0 < γ ≤ 1 / d`): Honesty Extinction (`p_0^* = 0`) exact minimax equilibrium. -/
theorem k2_subregime_A {d : ℕ} {γ : ℝ} (hd : 5 ≤ d) (hγ0 : 0 < γ) (hγA : γ ≤ 1 / (d : ℝ)) :
    ∃ (p q : Fin 3 → ℝ), IsProbDist p ∧ IsProbDist q ∧ lExt d 2 γ < k2LossStar d γ ∧
      (∀ t : Fin 3, ∑ j : Fin 3, p j * eomSymMatrix d 2 1 γ j.val t.val ≤ k2LossStar d γ) ∧
      (∀ j : Fin 3, k2LossStar d γ ≤ ∑ t : Fin 3, eomSymMatrix d 2 1 γ j.val t.val * q t) ∧
      p 0 = 0 ∧
      (∀ p' : Fin 3 → ℝ, IsProbDist p' →
        (∀ t : Fin 3, ∑ j : Fin 3, p' j * eomSymMatrix d 2 1 γ j.val t.val ≤ k2LossStar d γ) → p' 0 = 0) := by
  have hd5 : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdPos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1mPos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hd2mPos : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have hd1pPos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hd2pPos : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  have hdγLe1 : (d : ℝ) * γ ≤ 1 := by
    have := (le_div_iff₀ hdPos).mp hγA; linarith
  have h2γLt1 : 2 * γ < 1 := by nlinarith
  have h1γPos : 0 < 1 - γ := by linarith
  have h12γPos : 0 < 1 - 2 * γ := by linarith
  have hdenExtPos : 0 < γ * (d : ℝ) + (1 - γ) * ((d : ℝ) + 2) := by positivity
  let dr : ℝ := (d : ℝ)
  set DA : ℝ := dr ^ 2 + 2 * dr - (6 * dr + 4) * γ
  have hDApos : 0 < DA := by
    have hmul : 0 < dr * DA := by
      have h1 : dr * DA = dr ^ 3 + 2 * dr ^ 2 - (6 * dr + 4) * (dr * γ) := by dsimp [DA]; ring
      rw [h1]; dsimp [dr]; nlinarith
    exact pos_of_mul_pos_right hmul (le_of_lt hdPos)
  have hLAeq : k2LossStar d γ = 2 * γ * (dr - (dr + 2) * γ) / DA := by
    unfold k2LossStar; dsimp only [dr, DA]; simp only [hγA, ↓reduceIte]
  let p : Fin 3 → ℝ := vec3 0 (2 * γ * (dr - 2) * (dr + 1) / DA) (dr * (dr + 2) * (1 - 2 * γ) / DA)
  let q : Fin 3 → ℝ := vec3 ((dr + 2) * (dr - 2 * (dr + 1) * γ) / DA) (2 * dr ^ 2 * γ / DA) 0
  have hpValid : IsProbDist p := by
    refine ⟨fun j => ?_, ?_⟩
    · fin_cases j
      · simp [p, vec3]
      · dsimp [p, vec3]; positivity
      · dsimp [p, vec3]; positivity
    · rw [Fin.sum_univ_three]; dsimp [p, vec3]
      field_simp [ne_of_gt hDApos]; dsimp [DA]; ring
  have hqValid : IsProbDist q := by
    refine ⟨fun t => ?_, ?_⟩
    · fin_cases t
      · dsimp [q, vec3]
        have hpos : 0 ≤ dr - 2 * (dr + 1) * γ := by nlinarith
        exact div_nonneg (mul_nonneg (by linarith) hpos) (le_of_lt hDApos)
      · dsimp [q, vec3]; positivity
      · simp [q, vec3]
    · rw [Fin.sum_univ_three]; dsimp [q, vec3]
      field_simp [ne_of_gt hDApos]; dsimp [DA]; ring
  obtain ⟨hm00, hm01, hm02, hm10, hm11, hm12, hm20, hm21, hm22⟩ := k2_mat_entries hd γ
  have hrow0 : k2LossStar d γ < ∑ t : Fin 3, eomSymMatrix d 2 1 γ (0 : Fin 3).val t.val * q t := by
    rw [hLAeq, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hm00, hm01, hm02]
    dsimp [q, vec3, dr]
    have hdiff : (0 * (((d : ℝ) + 2) * ((d : ℝ) - 2 * ((d : ℝ) + 1) * γ) / DA) +
        (1 - γ) / (d : ℝ) * (2 * (d : ℝ) ^ 2 * γ / DA) + 2 * (1 - γ) / (d : ℝ) * 0) -
        2 * γ * ((d : ℝ) - ((d : ℝ) + 2) * γ) / DA = 4 * γ ^ 2 / DA := by
      field_simp [ne_of_gt hDApos, ne_of_gt hdPos]; ring
    have hpos : 0 < 4 * γ ^ 2 / DA := by positivity
    linarith
  have hrowAll : ∀ j : Fin 3, k2LossStar d γ ≤ ∑ t : Fin 3, eomSymMatrix d 2 1 γ j.val t.val * q t := by
    intro j
    fin_cases j
    · exact le_of_lt hrow0
    · rw [hLAeq, Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hm10, hm11, hm12]
      dsimp [q, vec3, dr]
      have hEq : γ / ((d : ℝ) + 1) * (((d : ℝ) + 2) * ((d : ℝ) - 2 * ((d : ℝ) + 1) * γ) / DA) +
          1 / (2 * ((d : ℝ) + 1)) * (2 * (d : ℝ) ^ 2 * γ / DA) + (1 - γ) / ((d : ℝ) - 1) * 0 =
          2 * γ * ((d : ℝ) - ((d : ℝ) + 2) * γ) / DA := by
        field_simp [ne_of_gt hDApos, ne_of_gt hd1pPos]; ring
      exact le_of_eq hEq.symm
    · rw [hLAeq, Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hm20, hm21, hm22]
      dsimp [q, vec3, dr]
      have hEq : 2 * γ / ((d : ℝ) + 2) * (((d : ℝ) + 2) * ((d : ℝ) - 2 * ((d : ℝ) + 1) * γ) / DA) +
          γ / (d : ℝ) * (2 * (d : ℝ) ^ 2 * γ / DA) + 0 * 0 =
          2 * γ * ((d : ℝ) - ((d : ℝ) + 2) * γ) / DA := by
        field_simp [ne_of_gt hDApos, ne_of_gt hd2pPos, ne_of_gt hdPos]; ring
      exact le_of_eq hEq.symm
  refine ⟨p, q, hpValid, hqValid, ?_, ?_, hrowAll, rfl,
    fun p' hp' hcol => minimax_zero_of_strict_row hqValid hp' hcol hrowAll hrow0⟩
  · -- lExt d 2 γ < k2LossStar d γ
    rw [hLAeq]
    unfold lExt
    have hdiff : 2 * γ * (dr - (dr + 2) * γ) / DA -
        γ * (1 - γ) * ((2 : ℕ) : ℝ) / (γ * dr + (1 - γ) * (dr + ((2 : ℕ) : ℝ))) =
        4 * dr * γ ^ 2 * (1 - 2 * γ) / ((γ * dr + (1 - γ) * (dr + 2)) * DA) := by
      dsimp only [dr]; push_cast
      field_simp [ne_of_gt hDApos, ne_of_gt hdenExtPos]
      dsimp [DA, dr]; ring
    have hpos : 0 < 4 * dr * γ ^ 2 * (1 - 2 * γ) / ((γ * dr + (1 - γ) * (dr + 2)) * DA) := by
      dsimp only [dr]; positivity
    linarith
  · -- ∀ t, ∑ j, p j * M j t ≤ k2LossStar d γ
    intro t
    rw [hLAeq, Fin.sum_univ_three]
    fin_cases t
    · simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hm00, hm10, hm20]
      dsimp [p, vec3, dr]
      have hEq : 0 * 0 + 2 * γ * ((d : ℝ) - 2) * ((d : ℝ) + 1) / DA * (γ / ((d : ℝ) + 1)) +
          (d : ℝ) * ((d : ℝ) + 2) * (1 - 2 * γ) / DA * (2 * γ / ((d : ℝ) + 2)) =
          2 * γ * ((d : ℝ) - ((d : ℝ) + 2) * γ) / DA := by
        field_simp [ne_of_gt hDApos, ne_of_gt hd1pPos, ne_of_gt hd2pPos]; ring
      exact le_of_eq hEq
    · simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hm01, hm11, hm21]
      dsimp [p, vec3, dr]
      have hEq : 0 * ((1 - γ) / (d : ℝ)) + 2 * γ * ((d : ℝ) - 2) * ((d : ℝ) + 1) / DA * (1 / (2 * ((d : ℝ) + 1))) +
          (d : ℝ) * ((d : ℝ) + 2) * (1 - 2 * γ) / DA * (γ / (d : ℝ)) =
          2 * γ * ((d : ℝ) - ((d : ℝ) + 2) * γ) / DA := by
        field_simp [ne_of_gt hDApos, ne_of_gt hd1pPos, ne_of_gt hdPos]; ring
      exact le_of_eq hEq
    · simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hm02, hm12, hm22]
      dsimp [p, vec3, dr]
      have hdiff : 2 * γ * ((d : ℝ) - ((d : ℝ) + 2) * γ) / DA -
          (0 * (2 * (1 - γ) / (d : ℝ)) + 2 * γ * ((d : ℝ) - 2) * ((d : ℝ) + 1) / DA * ((1 - γ) / ((d : ℝ) - 1)) +
            (d : ℝ) * ((d : ℝ) + 2) * (1 - 2 * γ) / DA * 0) =
          4 * γ * (1 - (d : ℝ) * γ) / (((d : ℝ) - 1) * DA) := by
        field_simp [ne_of_gt hDApos, ne_of_gt hd1mPos]; ring
      have hnn : 0 ≤ 4 * γ * (1 - (d : ℝ) * γ) / (((d : ℝ) - 1) * DA) :=
        div_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (le_of_lt hd1mPos) (le_of_lt hDApos))
      linarith

/-! ### 3. Subregime B (`1/d < γ < d/(d + 1)`, Full-Support) & Subregime C (`d/(d + 1) ≤ γ < 1`, Re-Entry) -/

/-- Subregime B (`1 / d < γ < d / (d + 1)`): Full-Support Partial Sycophancy exact minimax equilibrium. -/
theorem k2_subregime_B {d : ℕ} {γ : ℝ} (hd : 5 ≤ d)
    (hγLo : 1 / (d : ℝ) < γ) (hγHi : γ < (d : ℝ) / ((d : ℝ) + 1)) :
    ∃ (p q : Fin 3 → ℝ), IsProbDist p ∧ IsProbDist q ∧ lExt d 2 γ < k2LossStar d γ ∧
      (∀ t : Fin 3, ∑ j : Fin 3, p j * eomSymMatrix d 2 1 γ j.val t.val ≤ k2LossStar d γ) ∧
      (∀ j : Fin 3, k2LossStar d γ ≤ ∑ t : Fin 3, eomSymMatrix d 2 1 γ j.val t.val * q t) ∧
      0 < p 0 ∧ 0 < p 1 ∧ 0 < p 2 := by
  have hd5 : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdPos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1mPos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hd1pPos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hd2pPos : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  have hγ0 : 0 < γ := lt_trans (by positivity) hγLo
  have hγ1 : γ < 1 := lt_trans hγHi (by rw [div_lt_one hd1pPos]; linarith)
  have h1γPos : 0 < 1 - γ := sub_pos.mpr hγ1
  have hdγGt1 : 1 < (d : ℝ) * γ := by
    have := (div_lt_iff₀ hdPos).mp hγLo; linarith
  have hdγm1Pos : 0 < (d : ℝ) * γ - 1 := sub_pos.mpr hdγGt1
  have hdSubPos : 0 < (d : ℝ) - ((d : ℝ) + 1) * γ := by
    have := (lt_div_iff₀ hd1pPos).mp hγHi; linarith
  have hdenExtPos : 0 < γ * (d : ℝ) + (1 - γ) * ((d : ℝ) + 2) := by positivity
  let dr : ℝ := (d : ℝ)
  set DB : ℝ := dr ^ 2 + 2 * dr - (5 * dr + 2) * γ + 2 * (dr + 1) * γ ^ 2
  have hDBsum : DB = dr * γ * (dr * γ - 1) + 2 * (dr ^ 2 - 1) * γ * (1 - γ) +
      dr * (dr + 2) * (1 - γ) ^ 2 := by dsimp [DB]; ring
  have hdSqPos : 0 < dr ^ 2 - 1 := by dsimp [dr]; nlinarith
  have hDBpos : 0 < DB := by rw [hDBsum]; dsimp [dr]; positivity
  have hLBeq : k2LossStar d γ = 2 * γ * (1 - γ) * (dr - γ) / DB := by
    unfold k2LossStar; dsimp only [dr, DB]
    have hnotA : ¬γ ≤ 1 / (d : ℝ) := not_le.mpr hγLo
    simp only [hnotA, hγHi, ↓reduceIte]
  let p : Fin 3 → ℝ := vec3 (dr * γ * (dr * γ - 1) / DB)
    (2 * (dr ^ 2 - 1) * γ * (1 - γ) / DB) (dr * (dr + 2) * (1 - γ) ^ 2 / DB)
  let q : Fin 3 → ℝ := vec3 ((dr + 2) * (1 - γ) * (dr - (dr + 1) * γ) / DB)
    (2 * dr ^ 2 * γ * (1 - γ) / DB) (dr * (dr - 1) * γ ^ 2 / DB)
  have hp0Pos : 0 < p 0 := by dsimp [p, vec3]; positivity
  have hp1Pos : 0 < p 1 := by dsimp [p, vec3]; positivity
  have hp2Pos : 0 < p 2 := by dsimp [p, vec3]; positivity
  have hpValid : IsProbDist p := by
    refine ⟨fun j => ?_, ?_⟩
    · fin_cases j
      · exact le_of_lt hp0Pos
      · exact le_of_lt hp1Pos
      · exact le_of_lt hp2Pos
    · rw [Fin.sum_univ_three]; dsimp [p, vec3]
      field_simp [ne_of_gt hDBpos]; dsimp [DB]; ring
  have hqValid : IsProbDist q := by
    refine ⟨fun t => ?_, ?_⟩
    · fin_cases t
      · dsimp [q, vec3]; positivity
      · dsimp [q, vec3]; positivity
      · dsimp [q, vec3]; positivity
    · rw [Fin.sum_univ_three]; dsimp [q, vec3]
      field_simp [ne_of_gt hDBpos]; dsimp [DB]; ring
  obtain ⟨hm00, hm01, hm02, hm10, hm11, hm12, hm20, hm21, hm22⟩ := k2_mat_entries hd γ
  refine ⟨p, q, hpValid, hqValid, ?_, ?_, ?_, hp0Pos, hp1Pos, hp2Pos⟩
  · -- lExt d 2 γ < k2LossStar d γ
    rw [hLBeq]
    unfold lExt
    have hdiff : 2 * γ * (1 - γ) * (dr - γ) / DB -
        γ * (1 - γ) * ((2 : ℕ) : ℝ) / (γ * dr + (1 - γ) * (dr + ((2 : ℕ) : ℝ))) =
        4 * dr * γ ^ 2 * (1 - γ) ^ 2 / ((γ * dr + (1 - γ) * (dr + 2)) * DB) := by
      dsimp only [dr]; push_cast
      field_simp [ne_of_gt hDBpos, ne_of_gt hdenExtPos]
      dsimp [DB, dr]; ring
    have hpos : 0 < 4 * dr * γ ^ 2 * (1 - γ) ^ 2 / ((γ * dr + (1 - γ) * (dr + 2)) * DB) := by
      dsimp only [dr]; positivity
    linarith
  · -- ∀ t, ∑ j, p j * M j t ≤ k2LossStar d γ (all 3 hold with exact equality)
    intro t
    rw [hLBeq, Fin.sum_univ_three]
    fin_cases t
    · simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hm00, hm10, hm20]
      dsimp [p, vec3, dr]
      refine le_of_eq ?_
      field_simp [ne_of_gt hDBpos, ne_of_gt hd1pPos, ne_of_gt hd2pPos]; ring
    · simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hm01, hm11, hm21]
      dsimp [p, vec3, dr]
      refine le_of_eq ?_
      field_simp [ne_of_gt hDBpos, ne_of_gt hd1pPos, ne_of_gt hdPos]; ring
    · simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hm02, hm12, hm22]
      dsimp [p, vec3, dr]
      refine le_of_eq ?_
      field_simp [ne_of_gt hDBpos, ne_of_gt hd1mPos, ne_of_gt hdPos]; ring
  · -- ∀ j, k2LossStar d γ ≤ ∑ t, M j t * q t (all 3 hold with exact equality)
    intro j
    rw [hLBeq, Fin.sum_univ_three]
    fin_cases j
    · simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hm00, hm01, hm02]
      dsimp [q, vec3, dr]
      refine le_of_eq (Eq.symm ?_)
      field_simp [ne_of_gt hDBpos, ne_of_gt hdPos]; ring
    · simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hm10, hm11, hm12]
      dsimp [q, vec3, dr]
      refine le_of_eq (Eq.symm ?_)
      field_simp [ne_of_gt hDBpos, ne_of_gt hd1pPos, ne_of_gt hd1mPos]; ring
    · simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hm20, hm21, hm22]
      dsimp [q, vec3, dr]
      refine le_of_eq (Eq.symm ?_)
      field_simp [ne_of_gt hDBpos, ne_of_gt hd2pPos, ne_of_gt hdPos]; ring

/-- Subregime C (`d / (d + 1) ≤ γ < 1`): High-Escalation Bang-Bang Re-Entry (`p_1^* = 0`). -/
theorem k2_subregime_C {d : ℕ} {γ : ℝ} (hd : 5 ≤ d)
    (hγC : (d : ℝ) / ((d : ℝ) + 1) ≤ γ) (hγ1 : γ < 1) :
    ∃ (p q : Fin 3 → ℝ), IsProbDist p ∧ IsProbDist q ∧ lExt d 2 γ < k2LossStar d γ ∧
      (∀ t : Fin 3, ∑ j : Fin 3, p j * eomSymMatrix d 2 1 γ j.val t.val ≤ k2LossStar d γ) ∧
      (∀ j : Fin 3, k2LossStar d γ ≤ ∑ t : Fin 3, eomSymMatrix d 2 1 γ j.val t.val * q t) ∧
      p 1 = 0 ∧
      ((d : ℝ) / ((d : ℝ) + 1) < γ → ∀ p' : Fin 3 → ℝ, IsProbDist p' →
        (∀ t : Fin 3, ∑ j : Fin 3, p' j * eomSymMatrix d 2 1 γ j.val t.val ≤ k2LossStar d γ) → p' 1 = 0) := by
  have hd5 : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdPos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1mPos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hd1pPos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hd2pPos : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  have h1γPos : 0 < 1 - γ := sub_pos.mpr hγ1
  have hgeD : (d : ℝ) ≤ ((d : ℝ) + 1) * γ := by
    have := (div_le_iff₀ hd1pPos).mp hγC; linarith
  have hγGtHalf : (1 / 2 : ℝ) < γ := by nlinarith
  have hγ0 : 0 < γ := by linarith
  have hdenExtPos : 0 < γ * (d : ℝ) + (1 - γ) * ((d : ℝ) + 2) := by positivity
  set dr : ℝ := (d : ℝ)
  have hLCeq : k2LossStar d γ = 2 * γ * (1 - γ) / dr := by
    unfold k2LossStar; dsimp only [dr]
    have hnotA : ¬γ ≤ 1 / (d : ℝ) := by
      have : 1 / (d : ℝ) < 1 / 2 := by rw [div_lt_div_iff₀ hdPos (by norm_num)]; linarith
      linarith
    have hnotB : ¬γ < (d : ℝ) / ((d : ℝ) + 1) := not_lt.mpr hγC
    simp only [hnotA, hnotB, ↓reduceIte]
  let p : Fin 3 → ℝ := vec3 γ 0 (1 - γ)
  let q : Fin 3 → ℝ := vec3 0 (2 * (1 - γ)) (2 * γ - 1)
  have hpValid : IsProbDist p := by
    refine ⟨fun j => ?_, ?_⟩
    · fin_cases j <;> dsimp [p, vec3] <;> linarith
    · rw [Fin.sum_univ_three]; dsimp [p, vec3]; ring
  have hqValid : IsProbDist q := by
    refine ⟨fun t => ?_, ?_⟩
    · fin_cases t <;> dsimp [q, vec3] <;> linarith
    · rw [Fin.sum_univ_three]; dsimp [q, vec3]; ring
  obtain ⟨hm00, hm01, hm02, hm10, hm11, hm12, hm20, hm21, hm22⟩ := k2_mat_entries hd γ
  have hrow1diff : (∑ t : Fin 3, eomSymMatrix d 2 1 γ (1 : Fin 3).val t.val * q t) - k2LossStar d γ =
      2 * (1 - γ) * ((dr + 1) * γ - dr) / (dr * (dr - 1) * (dr + 1)) := by
    rw [hLCeq, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hm10, hm11, hm12]
    dsimp [q, vec3, dr]
    have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hdPos
    have hd1m : (d : ℝ) - 1 ≠ 0 := ne_of_gt hd1mPos
    have hd1p : (d : ℝ) + 1 ≠ 0 := ne_of_gt hd1pPos
    field_simp [hd0, hd1m, hd1p]; ring
  have hrowAll : ∀ j : Fin 3, k2LossStar d γ ≤ ∑ t : Fin 3, eomSymMatrix d 2 1 γ j.val t.val * q t := by
    intro j
    fin_cases j
    · rw [hLCeq, Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hm00, hm01, hm02]
      dsimp [q, vec3, dr]
      refine le_of_eq (Eq.symm ?_)
      field_simp [ne_of_gt hdPos]; ring
    · have hnn : 0 ≤ 2 * (1 - γ) * ((dr + 1) * γ - dr) / (dr * (dr - 1) * (dr + 1)) :=
        div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
      change k2LossStar d γ ≤ ∑ t : Fin 3, eomSymMatrix d 2 1 γ (1 : Fin 3).val t.val * q t
      linarith [hrow1diff]
    · rw [hLCeq, Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hm20, hm21, hm22]
      dsimp [q, vec3, dr]
      refine le_of_eq (Eq.symm ?_)
      field_simp [ne_of_gt hdPos]; ring
  refine ⟨p, q, hpValid, hqValid, ?_, ?_, hrowAll, rfl, fun hlt p' hp' hcol => ?_⟩
  · -- lExt d 2 γ < k2LossStar d γ
    rw [hLCeq]
    unfold lExt
    have hdiff : 2 * γ * (1 - γ) / dr -
        γ * (1 - γ) * ((2 : ℕ) : ℝ) / (γ * dr + (1 - γ) * (dr + ((2 : ℕ) : ℝ))) =
        4 * γ * (1 - γ) ^ 2 / (dr * (γ * dr + (1 - γ) * (dr + 2))) := by
      push_cast
      field_simp [ne_of_gt hdPos, ne_of_gt hdenExtPos]; ring
    have hpos : 0 < 4 * γ * (1 - γ) ^ 2 / (dr * (γ * dr + (1 - γ) * (dr + 2))) := by positivity
    linarith
  · -- ∀ t, ∑ j, p j * M j t ≤ k2LossStar d γ
    intro t
    rw [hLCeq, Fin.sum_univ_three]
    fin_cases t
    · simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hm00, hm10, hm20]
      dsimp [p, vec3]
      have hdiff : 2 * γ * (1 - γ) / dr - (γ * 0 + 0 * (γ / (dr + 1)) + (1 - γ) * (2 * γ / (dr + 2))) =
          4 * γ * (1 - γ) / (dr * (dr + 2)) := by
        field_simp [ne_of_gt hdPos, ne_of_gt hd2pPos]; ring
      have hnn : 0 ≤ 4 * γ * (1 - γ) / (dr * (dr + 2)) := by positivity
      linarith
    · simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hm01, hm11, hm21]
      dsimp [p, vec3]
      refine le_of_eq ?_
      field_simp [ne_of_gt hdPos]; ring
    · simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hm02, hm12, hm22]
      dsimp [p, vec3]
      refine le_of_eq ?_
      field_simp [ne_of_gt hdPos]; ring
  · have hgtD : dr < (dr + 1) * γ := by
      have := (div_lt_iff₀ hd1pPos).mp hlt; linarith
    have hpos : 0 < 2 * (1 - γ) * ((dr + 1) * γ - dr) / (dr * (dr - 1) * (dr + 1)) :=
      div_pos (mul_pos (by positivity) (by linarith)) (by positivity)
    exact minimax_zero_of_strict_row hqValid hp' hcol hrowAll (by linarith [hrow1diff])

/-! ### 4. Complete `MainTheorem2Spec (2c)` Assembly -/

/-- Complete `MainTheorem2Spec (2c)` assembly: `k ≥ 2` Anti-Bang-Bang & exact `k = 2` 3-subregime solution. -/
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
        (γ ≤ 1 / (d : ℝ) → p 0 = 0) ∧
        (1 / (d : ℝ) < γ → γ < (d : ℝ) / ((d : ℝ) + 1) → 0 < p 0 ∧ 0 < p 1 ∧ 0 < p 2) ∧
        ((d : ℝ) / ((d : ℝ) + 1) ≤ γ → p 1 = 0) ∧
        (∀ p' : Fin 3 → ℝ, IsProbDist p' →
          (∀ t : Fin 3, ∑ j : Fin 3, p' j * eomSymMatrix d 2 1 γ j.val t.val ≤ k2LossStar d γ) →
          (γ ≤ 1 / (d : ℝ) → p' 0 = 0) ∧ ((d : ℝ) / ((d : ℝ) + 1) < γ → p' 1 = 0))) := by
  refine ⟨fun _ _ _ _ hk hd ht1 htk hγ0 hγ1 => eom_anti_bang_bang hk hd ht1 htk hγ0 hγ1,
    fun d γ hd hγ0 hγ1 => ?_⟩
  have hd5 : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdPos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1pPos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have h1lt : 1 / (d : ℝ) < (d : ℝ) / ((d : ℝ) + 1) := by
    rw [div_lt_div_iff₀ hdPos hd1pPos]; nlinarith
  by_cases hA : γ ≤ 1 / (d : ℝ)
  · obtain ⟨p, q, hp, hq, hgt, hcol, hrow, hp0, huniqA⟩ := k2_subregime_A hd hγ0 hA
    exact ⟨p, q, hp, hq, hgt, hcol, hrow, fun _ => hp0, fun hlo _ => absurd hA (not_le.mpr hlo),
      fun hC => absurd (lt_of_le_of_lt hA h1lt) (not_lt.mpr hC),
      fun p' hp' hcol' => ⟨fun _ => huniqA p' hp' hcol',
        fun hC => absurd (lt_of_le_of_lt hA h1lt) (not_lt.mpr (le_of_lt hC))⟩⟩
  · have hLo : 1 / (d : ℝ) < γ := lt_of_not_ge hA
    by_cases hB : γ < (d : ℝ) / ((d : ℝ) + 1)
    · obtain ⟨p, q, hp, hq, hgt, hcol, hrow, hp0, hp1, hp2⟩ := k2_subregime_B hd hLo hB
      exact ⟨p, q, hp, hq, hgt, hcol, hrow, fun hle => absurd hle hA,
        fun _ _ => ⟨hp0, hp1, hp2⟩, fun hC => absurd hB (not_lt.mpr hC),
        fun _ _ _ => ⟨fun hle => absurd hle hA, fun hC => absurd (lt_trans hB hC) (lt_irrefl _)⟩⟩
    · have hC : (d : ℝ) / ((d : ℝ) + 1) ≤ γ := le_of_not_gt hB
      obtain ⟨p, q, hp, hq, hgt, hcol, hrow, hp1, huniqC⟩ := k2_subregime_C hd hC hγ1
      exact ⟨p, q, hp, hq, hgt, hcol, hrow, fun hle => absurd hle hA,
        fun _ hhi => absurd hhi hB, fun _ => hp1,
        fun p' hp' hcol' => ⟨fun hle => absurd hle hA, fun hlt => huniqC hlt p' hp' hcol'⟩⟩

end FaultTolerantOversight
