module

public import FaultTolerantOversight.Statement
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Fault-Tolerant Scalable Oversight (`FT-OVERSIGHT`)
## Module 1: Ky-Fan / Trimmed-Sum Identities, Minimax Duality & Lifted LP (`FaultTolerantOversight/KyFanLP.lean`)

Establishes:
1. Exact variational representations for the Ky-Fan `k`-norm `‖r‖_(k)` and trimmed sum
   `Trim_k(r, B)` for all `r ≥ 0` (`MainTheorem4Spec (4a-i)`).
2. Finite-family compact-convex von Neumann minimax via `geometric_hahn_banach_compact_closed`.
3. Weak and strong Farkas duality for generalized `fbs_k`, `k = 0` recovery (`FoundationSpec (F1)`),
   exact `O(Mn)` lifted LP equivalence (`MainTheorem4Spec (4a-ii)`), and the exact reduction from
   arbitrary 1-query randomized `OracleTree` verifiers to `(p, r)` (`MainTheorem1Spec (1b-ii)`).
-/

@[expose] public section

namespace FaultTolerantOversight

open Finset Filter Topology

/-! ### 1. Exact Variational Identities for Ky-Fan Norm & Trimmed Sum (`r ≥ 0`) -/

lemma powersetLe_nonempty {n : ℕ} (k : ℕ) (U : Finset (Fin n)) :
    (powersetLe k U).Nonempty :=
  ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Nat.zero_le k⟩⟩

lemma mem_powersetLe {n : ℕ} {k : ℕ} {U S : Finset (Fin n)} :
    S ∈ powersetLe k U ↔ S ⊆ U ∧ S.card ≤ k := by
  simp [powersetLe]

lemma sum_le_kyFanNorm {n : ℕ} {k : ℕ} {r : Fin n → ℝ} {S : Finset (Fin n)}
    (hS : S.card ≤ k) : ∑ i ∈ S, r i ≤ kyFanNorm k r := by
  unfold kyFanNorm
  exact Finset.le_sup' (f := fun T => ∑ i ∈ T, r i)
    (mem_powersetLe.mpr ⟨Finset.subset_univ S, hS⟩)

lemma kyFanNorm_nonneg {n : ℕ} {k : ℕ} {r : Fin n → ℝ} : 0 ≤ kyFanNorm k r := by
  simpa using sum_le_kyFanNorm (r := r) (S := (∅ : Finset (Fin n))) (Nat.zero_le k)

lemma kyFanNorm_le_variational {n : ℕ} {k : ℕ} {r : Fin n → ℝ} {τ : ℝ} {s : Fin n → ℝ}
    (hτ : 0 ≤ τ) (hs : ∀ i, 0 ≤ s i) (hdom : ∀ i, r i ≤ τ + s i) :
    kyFanNorm k r ≤ (k : ℝ) * τ + ∑ i : Fin n, s i := by
  unfold kyFanNorm
  refine Finset.sup'_le _ _ fun S hS => ?_
  have hScard : S.card ≤ k := (mem_powersetLe.mp hS).2
  calc
    ∑ i ∈ S, r i ≤ ∑ i ∈ S, (τ + s i) := Finset.sum_le_sum fun i _ => hdom i
    _ = (S.card : ℝ) * τ + ∑ i ∈ S, s i := by simp [Finset.sum_add_distrib]
    _ ≤ (k : ℝ) * τ + ∑ i : Fin n, s i :=
      add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hScard) hτ)
        (Finset.sum_le_univ_sum_of_nonneg hs)

theorem kyFanNorm_variational_attained {n : ℕ} (k : ℕ) (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i) :
    ∃ (τ : ℝ) (s : Fin n → ℝ), 0 ≤ τ ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, r i ≤ τ + s i) ∧
      kyFanNorm k r = (k : ℝ) * τ + ∑ i : Fin n, s i := by
  obtain ⟨S, hSmem, hSeq⟩ :=
    Finset.exists_mem_eq_sup' (powersetLe_nonempty k (Finset.univ : Finset (Fin n)))
      (fun T => ∑ i ∈ T, r i)
  have hSval : kyFanNorm k r = ∑ i ∈ S, r i := hSeq
  have hScard : S.card ≤ k := (mem_powersetLe.mp hSmem).2
  by_cases hk0 : k = 0
  · subst hk0
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hScard)
    by_cases hn : (Finset.univ : Finset (Fin n)).Nonempty
    · refine ⟨Finset.univ.sup' hn r, fun _ => 0, ?_, fun _ => le_rfl, fun i => ?_, ?_⟩
      · obtain ⟨i0, hi0⟩ := hn
        exact le_trans (hr i0) (Finset.le_sup' r hi0)
      · rw [add_zero]; exact Finset.le_sup' r (Finset.mem_univ i)
      · simp [hSval, hS0]
    · refine ⟨0, fun _ => 0, le_rfl, fun _ => le_rfl, fun i => ?_, ?_⟩
      · exfalso; exact hn ⟨i, Finset.mem_univ i⟩
      · simp [hSval, hS0]
  · by_cases hlt : S.card < k
    · refine ⟨0, r, le_rfl, hr, fun i => by linarith, ?_⟩
      have hout : ∀ j, j ∉ S → r j = 0 := by
        intro j hj
        have hcard' : (insert j S).card ≤ k := by
          rw [Finset.card_insert_of_notMem hj]; omega
        have hle := sum_le_kyFanNorm (r := r) hcard'
        rw [hSval, Finset.sum_insert hj] at hle
        linarith [hr j]
      have hsum : ∑ i : Fin n, r i = ∑ i ∈ S, r i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) ?_
        intro j _ hj; exact hout j hj
      simp [hSval, hsum]
    · have hcardEq : S.card = k := le_antisymm hScard (Nat.le_of_not_lt hlt)
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      set τ : ℝ := S.inf' hSne r
      set s : Fin n → ℝ := fun i => max (r i - τ) 0
      have hτ0 : 0 ≤ τ := Finset.le_inf' hSne r fun i _ => hr i
      have hs0 : ∀ i, 0 ≤ s i := fun i => le_max_right _ _
      have hdom : ∀ i, r i ≤ τ + s i := fun i => by
        dsimp [s]; linarith [le_max_left (r i - τ) 0]
      obtain ⟨i0, hi0, hτeq⟩ := Finset.exists_mem_eq_inf' hSne r
      have hout : ∀ j, j ∉ S → r j ≤ τ := by
        intro j hj
        have hcard' : (insert j (S.erase i0)).card ≤ k := by
          have hj' : j ∉ S.erase i0 := fun h => hj (Finset.mem_of_mem_erase h)
          rw [Finset.card_insert_of_notMem hj', Finset.card_erase_of_mem hi0]
          omega
        have hle := sum_le_kyFanNorm (r := r) hcard'
        have hj' : j ∉ S.erase i0 := fun h => hj (Finset.mem_of_mem_erase h)
        rw [Finset.sum_insert hj'] at hle
        have hadd := Finset.add_sum_erase S r hi0
        linarith [hSval, hτeq]
      have hsOut : ∀ j, j ∉ S → s j = 0 := fun j hj => max_eq_right (sub_nonpos.mpr (hout j hj))
      have hsIn : ∀ i ∈ S, s i = r i - τ := fun i hi =>
        max_eq_left (sub_nonneg.mpr (Finset.inf'_le r hi))
      have hsumS : ∑ i : Fin n, s i = ∑ i ∈ S, (r i - τ) := by
        calc
          ∑ i : Fin n, s i = ∑ i ∈ S, s i := by
            symm
            exact Finset.sum_subset (Finset.subset_univ S) fun j _ hj => hsOut j hj
          _ = ∑ i ∈ S, (r i - τ) := Finset.sum_congr rfl hsIn
      refine ⟨τ, s, hτ0, hs0, hdom, ?_⟩
      rw [hSval, hsumS, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcardEq]
      ring

lemma trimSum_le_sum_sdiff {n : ℕ} {k : ℕ} {r : Fin n → ℝ} {B S : Finset (Fin n)}
    (hSB : S ⊆ B) (hScard : S.card ≤ k) : trimSum k r B ≤ ∑ i ∈ B \ S, r i := by
  unfold trimSum
  exact Finset.inf'_le (f := fun T => ∑ i ∈ B \ T, r i) (mem_powersetLe.mpr ⟨hSB, hScard⟩)

lemma variational_le_trimSum {n : ℕ} {k : ℕ} {r : Fin n → ℝ} {B : Finset (Fin n)}
    {σ : ℝ} {η : Fin n → ℝ} (hσ : 0 ≤ σ) (hη : ∀ i ∈ B, η i ≤ r i ∧ η i ≤ σ) :
    (∑ i ∈ B, η i) - (k : ℝ) * σ ≤ trimSum k r B := by
  unfold trimSum
  refine Finset.le_inf' _ _ fun S hS => ?_
  rcases mem_powersetLe.mp hS with ⟨hSB, hScard⟩
  have hsplit : ∑ i ∈ B, η i = (∑ i ∈ B \ S, η i) + ∑ i ∈ S, η i := by
    rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hSB]
  have h1 : ∑ i ∈ B \ S, η i ≤ ∑ i ∈ B \ S, r i :=
    Finset.sum_le_sum fun i hi => (hη i (Finset.sdiff_subset hi)).1
  have h2 : ∑ i ∈ S, η i ≤ (k : ℝ) * σ := by
    calc
      ∑ i ∈ S, η i ≤ ∑ _i ∈ S, σ := Finset.sum_le_sum fun i hi => (hη i (hSB hi)).2
      _ = (S.card : ℝ) * σ := by simp
      _ ≤ (k : ℝ) * σ := mul_le_mul_of_nonneg_right (by exact_mod_cast hScard) hσ
  linarith

theorem trimSum_variational_attained {n : ℕ} (k : ℕ) (r : Fin n → ℝ) (B : Finset (Fin n))
    (hr : ∀ i, 0 ≤ r i) :
    ∃ (σ : ℝ) (η : Fin n → ℝ), 0 ≤ σ ∧ (∀ i ∈ B, 0 ≤ η i ∧ η i ≤ r i ∧ η i ≤ σ) ∧
      (∑ i ∈ B, η i) - (k : ℝ) * σ = trimSum k r B := by
  obtain ⟨S, hSmem, hSeq⟩ :=
    Finset.exists_mem_eq_inf' (powersetLe_nonempty k B) (fun T => ∑ i ∈ B \ T, r i)
  have hSval : trimSum k r B = ∑ i ∈ B \ S, r i := hSeq
  rcases mem_powersetLe.mp hSmem with ⟨hSB, hScard⟩
  by_cases hk0 : k = 0
  · subst hk0
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hScard)
    by_cases hBne : B.Nonempty
    · refine ⟨B.sup' hBne r, r, ?_, fun i hi => ⟨hr i, le_rfl, Finset.le_sup' r hi⟩, ?_⟩
      · obtain ⟨i0, hi0⟩ := hBne
        exact le_trans (hr i0) (Finset.le_sup' r hi0)
      · simp [hSval, hS0]
    · have hB0 : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBne
      refine ⟨0, fun _ => 0, le_rfl, fun i hi => by simp [hB0] at hi, ?_⟩
      rw [hSval]; simp [hB0]
  · by_cases hlt : S.card < k
    · have hzero : ∀ j ∈ B \ S, r j = 0 := by
        intro j hj
        have hjB : j ∈ B := (Finset.mem_sdiff.mp hj).1
        have hjS : j ∉ S := (Finset.mem_sdiff.mp hj).2
        have hsub' : insert j S ⊆ B := Finset.insert_subset hjB hSB
        have hcard' : (insert j S).card ≤ k := by rw [Finset.card_insert_of_notMem hjS]; omega
        have hle := trimSum_le_sum_sdiff (r := r) hsub' hcard'
        rw [hSval] at hle
        have hsdiff : B \ S = insert j (B \ insert j S) := by
          ext x; by_cases hxj : x = j <;> simp [hxj, hjB, hjS]
        have hjnotin : j ∉ B \ insert j S := by simp
        rw [hsdiff, Finset.sum_insert hjnotin] at hle
        linarith [hr j]
      have htrim0 : trimSum k r B = 0 := by
        rw [hSval]; exact Finset.sum_eq_zero hzero
      refine ⟨0, fun _ => 0, le_rfl, fun i _ => ⟨le_rfl, hr i, le_rfl⟩, ?_⟩
      simp [htrim0]
    · have hcardEq : S.card = k := le_antisymm hScard (Nat.le_of_not_lt hlt)
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      set σ : ℝ := S.inf' hSne r
      set η : Fin n → ℝ := fun i => min (r i) σ
      have hσ0 : 0 ≤ σ := Finset.le_inf' hSne r fun i _ => hr i
      obtain ⟨i0, hi0, hσeq⟩ := Finset.exists_mem_eq_inf' hSne r
      have hout : ∀ j ∈ B \ S, r j ≤ σ := by
        intro j hj
        have hjB : j ∈ B := (Finset.mem_sdiff.mp hj).1
        have hjS : j ∉ S := (Finset.mem_sdiff.mp hj).2
        have hj' : j ∉ S.erase i0 := fun h => hjS (Finset.mem_of_mem_erase h)
        have hsub' : insert j (S.erase i0) ⊆ B :=
          Finset.insert_subset hjB (Finset.Subset.trans (Finset.erase_subset _ _) hSB)
        have hcard' : (insert j (S.erase i0)).card ≤ k := by
          rw [Finset.card_insert_of_notMem hj', Finset.card_erase_of_mem hi0]; omega
        have hle := trimSum_le_sum_sdiff (r := r) hsub' hcard'
        rw [hSval] at hle
        have hs1 : ∑ i ∈ B, r i = (∑ i ∈ B \ S, r i) + ∑ i ∈ S, r i := by
          rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hSB]
        have hs2 : ∑ i ∈ B, r i = (∑ i ∈ B \ insert j (S.erase i0), r i) +
            ∑ i ∈ insert j (S.erase i0), r i := by
          rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hsub']
        have hs3 : ∑ i ∈ insert j (S.erase i0), r i = r j + ∑ i ∈ S.erase i0, r i :=
          Finset.sum_insert hj'
        have hs4 := Finset.add_sum_erase S r hi0
        linarith [hσeq]
      have hηIn : ∀ i ∈ S, η i = σ := fun i hi => min_eq_right (Finset.inf'_le r hi)
      have hηOut : ∀ j ∈ B \ S, η j = r j := fun j hj => min_eq_left (hout j hj)
      have hsplit : ∑ i ∈ B, η i = (∑ i ∈ B \ S, η i) + ∑ i ∈ S, η i := by
        rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hSB]
      refine ⟨σ, η, hσ0, fun i _ => ⟨le_min (hr i) hσ0, min_le_left _ _, min_le_right _ _⟩, ?_⟩
      rw [hsplit, Finset.sum_congr rfl hηOut, Finset.sum_congr rfl hηIn,
        Finset.sum_const, nsmul_eq_mul, hcardEq, hSval]
      ring

lemma sum_mul_le_kyFanNorm {n : ℕ} {k : ℕ} {r α : Fin n → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hα : ∀ i, 0 ≤ α i ∧ α i ≤ 1) (hαsum : ∑ i : Fin n, α i ≤ (k : ℝ)) :
    ∑ i : Fin n, α i * r i ≤ kyFanNorm k r := by
  obtain ⟨τ, s, hτ0, hs0, hdom, heq⟩ := kyFanNorm_variational_attained k r hr
  rw [heq]
  calc
    ∑ i : Fin n, α i * r i ≤ ∑ i : Fin n, α i * (τ + s i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hdom i) (hα i).1
    _ = (∑ i : Fin n, α i) * τ + ∑ i : Fin n, α i * s i := by
      simp [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ (k : ℝ) * τ + ∑ i : Fin n, 1 * s i :=
      add_le_add (mul_le_mul_of_nonneg_right hαsum hτ0)
        (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hα i).2 (hs0 i))
    _ = (k : ℝ) * τ + ∑ i : Fin n, s i := by simp

lemma trimSum_le_sum_one_sub_mul {n : ℕ} {k : ℕ} {r β : Fin n → ℝ} {B : Finset (Fin n)}
    (hr : ∀ i, 0 ≤ r i) (hβ : ∀ i ∈ B, 0 ≤ β i ∧ β i ≤ 1) (hβsum : ∑ i ∈ B, β i ≤ (k : ℝ)) :
    trimSum k r B ≤ ∑ i ∈ B, (1 - β i) * r i := by
  obtain ⟨σ, η, hσ0, hη, heq⟩ := trimSum_variational_attained k r B hr
  rw [← heq]
  have h1 : ∑ i ∈ B, (1 - β i) * η i ≤ ∑ i ∈ B, (1 - β i) * r i :=
    Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hη i hi).2.1 (sub_nonneg.mpr (hβ i hi).2)
  have h2 : ∑ i ∈ B, β i * η i ≤ (k : ℝ) * σ := by
    calc
      ∑ i ∈ B, β i * η i ≤ ∑ i ∈ B, β i * σ :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hη i hi).2.2 (hβ i hi).1
      _ = (∑ i ∈ B, β i) * σ := (Finset.sum_mul _ _ _).symm
      _ ≤ (k : ℝ) * σ := mul_le_mul_of_nonneg_right hβsum hσ0
  have h3 : ∑ i ∈ B, (1 - β i) * η i = (∑ i ∈ B, η i) - ∑ i ∈ B, β i * η i := by
    simp [sub_mul, Finset.sum_sub_distrib]
  linarith

/-! ### 2. Finite-Family Compact-Convex Von Neumann Minimax via Hahn-Banach -/

lemma continuousOn_finset_inf' {E ι : Type*} [TopologicalSpace E] [DecidableEq ι]
    (J : Finset ι) (hJ : J.Nonempty) (K : Set E) (L : ι → E → ℝ)
    (hL : ∀ j ∈ J, ContinuousOn (L j) K) :
    ContinuousOn (fun x => J.inf' hJ (fun j => L j x)) K := by
  induction J using Finset.cons_induction with
  | empty => exact absurd hJ Finset.not_nonempty_empty
  | cons a s ha ih =>
    by_cases hs : s.Nonempty
    · have hEq : (fun x => (Finset.cons a s ha).inf' hJ (fun j => L j x)) =
          (fun x => (L a x + s.inf' hs (fun j => L j x) - |L a x - s.inf' hs (fun j => L j x)|) / 2) := by
        ext x
        rw [Finset.inf'_cons (f := fun j => L j x) hs]
        cases le_total (L a x) (s.inf' hs (fun j => L j x)) with
        | inl h => rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
        | inr h => rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
      rw [hEq]
      have haCont := hL a (Finset.mem_cons_self a s)
      have hsCont := ih hs fun j hj => hL j (Finset.mem_cons_of_mem hj)
      exact ((haCont.add hsCont).sub (haCont.sub hsCont).abs).div_const 2
    · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst hs0
      have hEq : (fun x => (Finset.cons a ∅ ha).inf' hJ (fun j => L j x)) = L a := by
        ext x; simp
      rw [hEq]
      exact hL a (Finset.mem_cons_self a ∅)

lemma strongDual_fin_apply {α : Type*} [Fintype α] [DecidableEq α]
    (f : StrongDual ℝ (α → ℝ)) (y : α → ℝ) :
    f y = ∑ j : α, y j * f (Pi.single j 1) := by
  have hy : y = ∑ j : α, y j • Pi.single j (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hy]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]

/-- Finite-family compact-convex von Neumann minimax theorem proved from
    Mathlib's `geometric_hahn_banach_compact_closed`. -/
theorem compact_convex_finset_minimax
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [DecidableEq ι] (J : Finset ι) (hJ : J.Nonempty)
    (K : Set E) (hKc : Convex ℝ K) (hKcomp : IsCompact K) (hKne : K.Nonempty)
    (L : ι → E → ℝ)
    (hLaff : ∀ j ∈ J, ∀ x ∈ K, ∀ y ∈ K, ∀ a b : ℝ,
      0 ≤ a → 0 ≤ b → a + b = 1 → L j (a • x + b • y) = a * L j x + b * L j y)
    (hLcont : ∀ j ∈ J, ContinuousOn (L j) K) :
    ∃ (xStar : E) (μ : ι → ℝ),
      xStar ∈ K ∧ IsFinsetProbDist J μ ∧
      (∀ x ∈ K, J.inf' hJ (fun j => L j x) ≤ J.inf' hJ (fun j => L j xStar)) ∧
      (∀ x ∈ K, ∑ j ∈ J, μ j * L j x ≤ J.inf' hJ (fun j => L j xStar)) := by
  have hφcont := continuousOn_finset_inf' J hJ K L hLcont
  obtain ⟨xStar, hxStar, hmax⟩ := hKcomp.exists_isMaxOn hKne hφcont
  set V : ℝ := J.inf' hJ (fun j => L j xStar)
  have hVmax : ∀ x ∈ K, J.inf' hJ (fun j => L j x) ≤ V := fun x hx => hmax hx
  -- Separation step: for every ε > 0 there is a simplex distribution on J bounding all x ∈ K by V + ε
  let Sub := { j : ι // j ∈ J }
  have hsep : ∀ ε : ℝ, 0 < ε →
      ∃ ν : Sub → ℝ, (∀ j, 0 ≤ ν j) ∧ (∑ j : Sub, ν j = 1) ∧
        ∀ x ∈ K, ∑ j : Sub, ν j * L j.1 x ≤ V + ε := by
    intro ε hε
    let T : E → (Sub → ℝ) := fun x j => L j.1 x
    let s : Set (Sub → ℝ) := T '' K
    let t : Set (Sub → ℝ) := { y | ∀ j : Sub, V + ε ≤ y j }
    have hTcont : ContinuousOn T K := continuousOn_pi.mpr fun j => hLcont j.1 j.2
    have hsComp : IsCompact s := hKcomp.image_of_continuousOn hTcont
    have hsConv : Convex ℝ s := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
      refine ⟨a • x + b • y, hKc hx hy ha hb hab, ?_⟩
      ext j
      simpa [T, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        hLaff j.1 j.2 x hx y hy a b ha hb hab
    have htConv : Convex ℝ t := by
      intro y₁ hy₁ y₂ hy₂ a b ha hb hab j
      calc
        V + ε = (a + b) * (V + ε) := by rw [hab, one_mul]
        _ = a * (V + ε) + b * (V + ε) := by ring
        _ ≤ a * y₁ j + b * y₂ j := add_le_add
          (mul_le_mul_of_nonneg_left (hy₁ j) ha) (mul_le_mul_of_nonneg_left (hy₂ j) hb)
    have htClosed : IsClosed t := by
      have htEq : t = ⋂ j : Sub, (fun y : Sub → ℝ => y j) ⁻¹' Set.Ici (V + ε) := by
        ext y; simp [t]
      rw [htEq]
      exact isClosed_iInter fun j => isClosed_Ici.preimage (continuous_apply j)
    have hdisj : Disjoint s t := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ hxt
      have hle : V + ε ≤ J.inf' hJ (fun j => L j x) :=
        Finset.le_inf' hJ _ fun j hj => hxt ⟨j, hj⟩
      linarith [hVmax x hx]
    obtain ⟨f, u, w, hfu, huw, hfw⟩ :=
      geometric_hahn_banach_compact_closed hsConv hsComp htConv htClosed hdisj
    set c : Sub → ℝ := fun j => f (Pi.single j 1)
    have hc_nonneg : ∀ j : Sub, 0 ≤ c j := by
      intro j
      by_contra hlt
      push Not at hlt
      set y0 : Sub → ℝ := fun _ => V + ε
      set r : ℝ := (|f y0| + |w| + 1) / (-c j)
      have hrpos : 0 < r := div_pos (by positivity) (neg_pos.mpr hlt)
      have hyr : y0 + r • Pi.single j (1 : ℝ) ∈ t := by
        intro i
        by_cases hij : i = j
        · subst hij; simp [y0, le_of_lt hrpos]
        · simp [y0, Pi.single_eq_of_ne hij]
      have hwlt := hfw _ hyr
      rw [map_add, map_smul, smul_eq_mul] at hwlt
      have hrc : r * c j = -(|f y0| + |w| + 1) := by
        dsimp [r]
        have hne : c j ≠ 0 := ne_of_lt hlt
        field_simp
      have hfabs := le_abs_self (f y0)
      have hwabs := neg_abs_le w
      linarith
    have hsum_pos : 0 < ∑ j : Sub, c j := by
      have hge : 0 ≤ ∑ j : Sub, c j := Finset.sum_nonneg fun j _ => hc_nonneg j
      rcases lt_or_eq_of_le hge with hpos | hzero
      · exact hpos
      · exfalso
        have hall : ∀ j : Sub, c j = 0 := fun j =>
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hc_nonneg i).mp hzero.symm j (Finset.mem_univ j)
        have hfa : f (T xStar) = 0 := by rw [strongDual_fin_apply]; simp [c, hall]
        have hfb : f (fun _ => V + ε) = 0 := by rw [strongDual_fin_apply]; simp [c, hall]
        have h1 := hfu (T xStar) ⟨xStar, hxStar, rfl⟩
        have h2 := hfw (fun _ => V + ε) (fun _ => le_rfl)
        linarith
    set Ssum : ℝ := ∑ j : Sub, c j
    refine ⟨fun j => c j / Ssum, fun j => div_nonneg (hc_nonneg j) (le_of_lt hsum_pos), ?_, ?_⟩
    · rw [← Finset.sum_div, div_self (ne_of_gt hsum_pos)]
    · intro x hx
      have h1 : f (T x) < f (fun _ => V + ε) :=
        lt_trans (hfu (T x) ⟨x, hx, rfl⟩) (lt_trans huw (hfw (fun _ => V + ε) (fun _ => le_rfl)))
      have hfx : f (T x) = ∑ j : Sub, L j.1 x * c j := strongDual_fin_apply f (T x)
      have hfy : f (fun _ => V + ε) = (V + ε) * Ssum := by
        rw [strongDual_fin_apply]; simp [Ssum, c, Finset.mul_sum]
      have hsum_eq : ∑ j : Sub, (c j / Ssum) * L j.1 x = f (T x) / Ssum := by
        rw [hfx, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hsum_eq, div_le_iff₀ hsum_pos]
      linarith
  -- Compactness of simplex Δ on Sub passes ε_m = 1/(m+1) → 0
  let Δ : Set (Sub → ℝ) := { ν | (∀ j, 0 ≤ ν j) ∧ ∑ j : Sub, ν j = 1 }
  have hΔcomp : IsCompact Δ := by
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun (_ : Sub) => isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_ ?_
    · have h1 : IsClosed { ν : Sub → ℝ | ∀ j, 0 ≤ ν j } := by
        have : { ν : Sub → ℝ | ∀ j, 0 ≤ ν j } =
            ⋂ j : Sub, (fun ν : Sub → ℝ => ν j) ⁻¹' Set.Ici 0 := by ext ν; simp
        rw [this]
        exact isClosed_iInter fun j => isClosed_Ici.preimage (continuous_apply j)
      have hsumCont : Continuous (fun ν : Sub → ℝ => ∑ j : Sub, ν j) := by
        have hgen : ∀ S : Finset Sub, Continuous (fun ν : Sub → ℝ => ∑ j ∈ S, ν j) := by
          intro S; induction S using Finset.cons_induction with
          | empty => simpa using continuous_const
          | cons a s ha ih =>
            simp_rw [Finset.sum_cons]
            exact (continuous_apply a).add ih
        exact hgen Finset.univ
      have h2 : IsClosed { ν : Sub → ℝ | ∑ j : Sub, ν j = 1 } :=
        isClosed_eq hsumCont continuous_const
      exact h1.inter h2
    · intro ν hν j _
      refine ⟨hν.1 j, ?_⟩
      have hle : ν j ≤ ∑ i : Sub, ν i :=
        Finset.single_le_sum (fun i _ => hν.1 i) (Finset.mem_univ j)
      linarith [hν.2]
  choose νSeq hνnn hνsum hνbd using fun m : ℕ =>
    hsep (1 / ((m : ℝ) + 1)) (by positivity)
  obtain ⟨νStar, hνStarMem, φ, hφmono, hφlim⟩ :=
    hΔcomp.tendsto_subseq (fun m => ⟨hνnn m, hνsum m⟩)
  let μ : ι → ℝ := fun j => if h : j ∈ J then νStar ⟨j, h⟩ else 0
  refine ⟨xStar, μ, hxStar, ⟨?_, ?_, ?_⟩, hVmax, ?_⟩
  · intro j hj; simp [μ, hj, hνStarMem.1 ⟨j, hj⟩]
  · intro j hj; simp [μ, hj]
  · calc
      ∑ j ∈ J, μ j = ∑ j : Sub, νStar j := by
        rw [← Finset.sum_attach J μ]
        refine Finset.sum_congr rfl fun j _ => by simp [μ, j.2]
      _ = 1 := hνStarMem.2
  · intro x hx
    have hLlim : Tendsto (fun m => ∑ j : Sub, νSeq (φ m) j * L j.1 x) atTop
        (nhds (∑ j : Sub, νStar j * L j.1 x)) := by
      have hgen : ∀ S : Finset Sub,
          Tendsto (fun m => ∑ j ∈ S, νSeq (φ m) j * L j.1 x) atTop
            (nhds (∑ j ∈ S, νStar j * L j.1 x)) := by
        intro S; induction S using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          simp_rw [Finset.sum_cons]
          exact (((continuous_apply a).continuousAt.tendsto.comp hφlim).mul_const (L a.1 x)).add ih
      exact hgen Finset.univ
    have hRlim : Tendsto (fun m => V + 1 / ((φ m : ℝ) + 1)) atTop (nhds (V + 0)) := by
      refine tendsto_const_nhds.add ?_
      have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [one_div, Function.comp_def] using h1.comp hφmono.tendsto_atTop
    have hle : ∑ j : Sub, νStar j * L j.1 x ≤ V := by
      simpa using le_of_tendsto_of_tendsto hLlim hRlim
        (Eventually.of_forall fun m => hνbd (φ m) x hx)
    have hEq : ∑ j ∈ J, μ j * L j x = ∑ j : Sub, νStar j * L j.1 x := by
      rw [← Finset.sum_attach J (fun j => μ j * L j x)]
      refine Finset.sum_congr rfl fun j _ => by simp [μ, j.2]
    rw [hEq]
    exact hle

/-! ### 3. Weak & Strong Farkas Duality for `fbs_k`, Lifted LP & `k = 0` Recovery -/

lemma sum_filter_mem_comm {n : ℕ} (B_fam : Finset (Finset (Fin n)))
    (f : Finset (Fin n) → Fin n → ℝ) :
    ∑ B ∈ B_fam, ∑ i ∈ B, f B i =
      ∑ i : Fin n, ∑ B ∈ B_fam.filter (fun B => i ∈ B), f B i := by
  calc
    ∑ B ∈ B_fam, ∑ i ∈ B, f B i =
        ∑ B ∈ B_fam, ∑ i : Fin n, if i ∈ B then f B i else 0 :=
      Finset.sum_congr rfl fun B _ => by rw [Finset.sum_ite_mem]; simp
    _ = ∑ i : Fin n, ∑ B ∈ B_fam, if i ∈ B then f B i else 0 := Finset.sum_comm
    _ = ∑ i : Fin n, ∑ B ∈ B_fam.filter (fun B => i ∈ B), f B i :=
      Finset.sum_congr rfl fun i _ => (Finset.sum_filter _ _).symm

/-- Weak Farkas duality for generalized fractional block sensitivity `fbs_k`. -/
theorem fbs_weak_duality {n k : ℕ} (hn : 0 < n) (B_fam : Finset (Finset (Fin n)))
    (hB : B_fam.Nonempty) (γ : ℝ) (_hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (p r : Fin n → ℝ) (hp : FBSPrimalFeasible p r)
    (μ : Finset (Fin n) → ℝ) (α : Fin n → ℝ) (β : Finset (Fin n) → Fin n → ℝ)
    (hd : FBSDualFeasible B_fam k μ α β) :
    fbsPrimalObj B_fam hB k γ p r ≤ fbsDualObj hn B_fam γ μ α β := by
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  have hr0 : ∀ i, 0 ≤ r i := fun i => (hp.2 i).1
  have hrp : ∀ i, r i ≤ p i := fun i => (hp.2 i).2
  have hinf : B_fam.inf' hB (fun B => γ * (∑ i ∈ B, p i) + (1 - γ) * trimSum k r B) ≤
      ∑ B ∈ B_fam, μ B * (γ * (∑ i ∈ B, p i) + (1 - γ) * ∑ i ∈ B, (1 - β B i) * r i) := by
    calc
      B_fam.inf' hB (fun B => γ * (∑ i ∈ B, p i) + (1 - γ) * trimSum k r B)
          = ∑ B ∈ B_fam, μ B * B_fam.inf' hB
              (fun B => γ * (∑ i ∈ B, p i) + (1 - γ) * trimSum k r B) := by
            rw [← Finset.sum_mul, hd.1.2.2, one_mul]
      _ ≤ ∑ B ∈ B_fam, μ B * (γ * (∑ i ∈ B, p i) + (1 - γ) * trimSum k r B) :=
            Finset.sum_le_sum fun B hBm =>
              mul_le_mul_of_nonneg_left (Finset.inf'_le _ hBm) (hd.1.1 B hBm)
      _ ≤ ∑ B ∈ B_fam, μ B * (γ * (∑ i ∈ B, p i) + (1 - γ) * ∑ i ∈ B, (1 - β B i) * r i) := by
            refine Finset.sum_le_sum fun B hBm => mul_le_mul_of_nonneg_left ?_ (hd.1.1 B hBm)
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (trimSum_le_sum_one_sub_mul hr0 (hd.2.2.2 B hBm).1 (hd.2.2.2 B hBm).2) h1γ)
  have hsw1 : ∑ B ∈ B_fam, μ B * (∑ i ∈ B, p i) =
      ∑ i : Fin n, (∑ B ∈ B_fam.filter (fun B => i ∈ B), μ B) * p i := by
    calc
      ∑ B ∈ B_fam, μ B * (∑ i ∈ B, p i) = ∑ B ∈ B_fam, ∑ i ∈ B, μ B * p i :=
        Finset.sum_congr rfl fun B _ => Finset.mul_sum B p (μ B)
      _ = ∑ i : Fin n, ∑ B ∈ B_fam.filter (fun B => i ∈ B), μ B * p i :=
        sum_filter_mem_comm B_fam (fun B i => μ B * p i)
      _ = ∑ i : Fin n, (∑ B ∈ B_fam.filter (fun B => i ∈ B), μ B) * p i :=
        Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
  have hsw2 : ∑ B ∈ B_fam, μ B * (∑ i ∈ B, (1 - β B i) * r i) =
      ∑ i : Fin n, (∑ B ∈ B_fam.filter (fun B => i ∈ B), μ B * (1 - β B i)) * r i := by
    calc
      ∑ B ∈ B_fam, μ B * (∑ i ∈ B, (1 - β B i) * r i)
          = ∑ B ∈ B_fam, ∑ i ∈ B, μ B * (1 - β B i) * r i :=
        Finset.sum_congr rfl fun B _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin n, ∑ B ∈ B_fam.filter (fun B => i ∈ B), μ B * (1 - β B i) * r i :=
        sum_filter_mem_comm B_fam (fun B i => μ B * (1 - β B i) * r i)
      _ = ∑ i : Fin n, (∑ B ∈ B_fam.filter (fun B => i ∈ B), μ B * (1 - β B i)) * r i :=
        Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
  have hkf : ∑ i : Fin n, α i * r i ≤ kyFanNorm k r :=
    sum_mul_le_kyFanNorm hr0 hd.2.1 hd.2.2.1
  have hcomb : fbsPrimalObj B_fam hB k γ p r ≤
      ∑ i : Fin n, fbsDualCoord B_fam γ μ α β i * p i := by
    have hsplit : ∑ B ∈ B_fam, μ B * (γ * (∑ i ∈ B, p i) + (1 - γ) * ∑ i ∈ B, (1 - β B i) * r i) =
        γ * (∑ B ∈ B_fam, μ B * (∑ i ∈ B, p i)) +
          (1 - γ) * (∑ B ∈ B_fam, μ B * (∑ i ∈ B, (1 - β B i) * r i)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun B _ => by ring
    have hstep : fbsPrimalObj B_fam hB k γ p r ≤
        ∑ i : Fin n, (γ * (∑ B ∈ B_fam.filter (fun B => i ∈ B), μ B) * p i +
          (1 - γ) * ((∑ B ∈ B_fam.filter (fun B => i ∈ B), μ B * (1 - β B i)) - α i) * r i) := by
      unfold fbsPrimalObj
      have hsub : (1 - γ) * ∑ i : Fin n, α i * r i ≤ (1 - γ) * kyFanNorm k r :=
        mul_le_mul_of_nonneg_left hkf h1γ
      have hlin : γ * (∑ i : Fin n, (∑ B ∈ B_fam.filter (fun B => i ∈ B), μ B) * p i) +
            (1 - γ) * (∑ i : Fin n, (∑ B ∈ B_fam.filter (fun B => i ∈ B), μ B * (1 - β B i)) * r i) -
            (1 - γ) * (∑ i : Fin n, α i * r i) =
          ∑ i : Fin n, (γ * (∑ B ∈ B_fam.filter (fun B => i ∈ B), μ B) * p i +
            (1 - γ) * ((∑ B ∈ B_fam.filter (fun B => i ∈ B), μ B * (1 - β B i)) - α i) * r i) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsplit, hsw1, hsw2] at hinf
      linarith
    refine le_trans hstep (Finset.sum_le_sum fun i _ => ?_)
    unfold fbsDualCoord
    set cB := ∑ B ∈ B_fam.filter (fun B => i ∈ B), μ B * (1 - β B i)
    have hmax1 : (cB - α i) * r i ≤ max 0 (cB - α i) * r i :=
      mul_le_mul_of_nonneg_right (le_max_right 0 (cB - α i)) (hr0 i)
    have hmax2 : max 0 (cB - α i) * r i ≤ max 0 (cB - α i) * p i :=
      mul_le_mul_of_nonneg_left (hrp i) (le_max_left 0 (cB - α i))
    have h1 : (1 - γ) * (cB - α i) * r i ≤ (1 - γ) * max 0 (cB - α i) * p i := by
      have := mul_le_mul_of_nonneg_left (le_trans hmax1 hmax2) h1γ
      linarith
    linarith
  calc
    fbsPrimalObj B_fam hB k γ p r ≤ ∑ i : Fin n, fbsDualCoord B_fam γ μ α β i * p i := hcomb
    _ ≤ ∑ i : Fin n, fbsDualObj hn B_fam γ μ α β * p i :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right
          (Finset.le_sup' (fbsDualCoord B_fam γ μ α β) (Finset.mem_univ i)) (hp.1.1 i)
    _ = fbsDualObj hn B_fam γ μ α β := by rw [← Finset.mul_sum, hp.1.2, mul_one]

/-- Strong Farkas duality for `fbs_k` via `compact_convex_finset_minimax`. -/
theorem fbs_strong_duality {n k : ℕ} (hn : 0 < n) (B_fam : Finset (Finset (Fin n)))
    (hB : B_fam.Nonempty) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∃ (pStar rStar : Fin n → ℝ) (μStar : Finset (Fin n) → ℝ)
      (αStar : Fin n → ℝ) (βStar : Finset (Fin n) → Fin n → ℝ),
      FBSPrimalFeasible pStar rStar ∧
      FBSDualFeasible B_fam k μStar αStar βStar ∧
      fbsPrimalObj B_fam hB k γ pStar rStar = fbsDualObj hn B_fam γ μStar αStar βStar ∧
      (∀ p r : Fin n → ℝ, FBSPrimalFeasible p r →
        fbsPrimalObj B_fam hB k γ p r ≤ fbsPrimalObj B_fam hB k γ pStar rStar) := by
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  let E := (Fin n → ℝ) × (Fin n → ℝ)
  let K : Set E := { pr | FBSPrimalFeasible pr.1 pr.2 }
  have hKc : Convex ℝ K := by
    rintro ⟨p1, r1⟩ ⟨⟨hp10, hp1s⟩, hr1⟩ ⟨p2, r2⟩ ⟨⟨hp20, hp2s⟩, hr2⟩ a b ha hb hab
    refine ⟨⟨fun i => add_nonneg (mul_nonneg ha (hp10 i)) (mul_nonneg hb (hp20 i)), ?_⟩, fun i => ?_⟩
    · show ∑ i : Fin n, (a * p1 i + b * p2 i) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1s, hp2s]
      linarith
    · constructor
      · exact add_nonneg (mul_nonneg ha (hr1 i).1) (mul_nonneg hb (hr2 i).1)
      · exact add_le_add (mul_le_mul_of_nonneg_left (hr1 i).2 ha)
          (mul_le_mul_of_nonneg_left (hr2 i).2 hb)
  have hKcomp : IsCompact K := by
    let Box : Set (Fin n → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
    have hBox : IsCompact (Box ×ˢ Box) :=
      (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
    refine IsCompact.of_isClosed_subset hBox ?_ ?_
    · have hsumC : Continuous (fun pr : E => ∑ i : Fin n, pr.1 i) := by
        have hgen : ∀ S : Finset (Fin n), Continuous (fun pr : E => ∑ i ∈ S, pr.1 i) := by
          intro S; induction S using Finset.cons_induction with
          | empty => simp; exact continuous_const
          | cons a s ha ih =>
            simp_rw [Finset.sum_cons]
            exact ((continuous_apply a).comp continuous_fst).add ih
        exact hgen Finset.univ
      have h1 : IsClosed { pr : E | ∀ i, 0 ≤ pr.1 i } := by
        have : { pr : E | ∀ i, 0 ≤ pr.1 i } =
            ⋂ i : Fin n, (fun pr : E => pr.1 i) ⁻¹' Set.Ici 0 := by ext pr; simp
        rw [this]; exact isClosed_iInter fun i => isClosed_Ici.preimage ((continuous_apply i).comp continuous_fst)
      have h2 : IsClosed { pr : E | ∑ i : Fin n, pr.1 i = 1 } := isClosed_eq hsumC continuous_const
      have h3 : IsClosed { pr : E | ∀ i, 0 ≤ pr.2 i } := by
        have : { pr : E | ∀ i, 0 ≤ pr.2 i } =
            ⋂ i : Fin n, (fun pr : E => pr.2 i) ⁻¹' Set.Ici 0 := by ext pr; simp
        rw [this]; exact isClosed_iInter fun i => isClosed_Ici.preimage ((continuous_apply i).comp continuous_snd)
      have h4 : IsClosed { pr : E | ∀ i, pr.2 i ≤ pr.1 i } := by
        have : { pr : E | ∀ i, pr.2 i ≤ pr.1 i } =
            ⋂ i : Fin n, { pr : E | pr.2 i ≤ pr.1 i } := by ext pr; simp
        rw [this]
        exact isClosed_iInter fun i =>
          isClosed_le ((continuous_apply i).comp continuous_snd) ((continuous_apply i).comp continuous_fst)
      have hKeq : K = ({ pr : E | ∀ i, 0 ≤ pr.1 i } ∩ { pr : E | ∑ i : Fin n, pr.1 i = 1 }) ∩
          ({ pr : E | ∀ i, 0 ≤ pr.2 i } ∩ { pr : E | ∀ i, pr.2 i ≤ pr.1 i }) := by
        ext ⟨p, r⟩; simp [K, FBSPrimalFeasible, IsProbDist, forall_and]
      rw [hKeq]; exact (h1.inter h2).inter (h3.inter h4)
    · rintro ⟨p, r⟩ ⟨⟨hp0, hps⟩, hr⟩
      refine ⟨fun i _ => ⟨hp0 i, ?_⟩, fun i _ => ⟨(hr i).1, ?_⟩⟩
      · have := Finset.single_le_sum (fun j _ => hp0 j) (Finset.mem_univ i); linarith
      · have := Finset.single_le_sum (fun j _ => hp0 j) (Finset.mem_univ i); linarith [(hr i).2]
  have hKne : K.Nonempty := by
    refine ⟨(Pi.single ⟨0, hn⟩ 1, 0), ⟨fun i => ?_, ?_⟩, fun i => ?_⟩
    · by_cases hi : i = ⟨0, hn⟩ <;> simp [hi]
    · simp
    · by_cases hi : i = ⟨0, hn⟩ <;> simp [hi]
  let Idx := Finset (Fin n) × Finset (Fin n) × Finset (Fin n)
  let J : Finset Idx := B_fam.biUnion fun B =>
    (powersetLe k B).biUnion fun SB => (powersetLe k Finset.univ).image fun S0 => (B, SB, S0)
  have hJmem : ∀ x : Idx, x ∈ J ↔ x.1 ∈ B_fam ∧ x.2.1 ∈ powersetLe k x.1 ∧ x.2.2 ∈ powersetLe k Finset.univ := by
    intro ⟨B, SB, S0⟩
    simp only [J, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, a1, ha1, a2, ha2, h⟩; cases h; exact ⟨ha, ha1, ha2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨B, h1, SB, h2, S0, h3, rfl⟩
  have hJne : J.Nonempty := by
    obtain ⟨B0, hB0⟩ := hB
    exact ⟨(B0, ∅, ∅), (hJmem _).mpr ⟨hB0, mem_powersetLe.mpr ⟨Finset.empty_subset _, Nat.zero_le _⟩,
      mem_powersetLe.mpr ⟨Finset.empty_subset _, Nat.zero_le _⟩⟩⟩
  let L : Idx → E → ℝ := fun j pr =>
    γ * (∑ i ∈ j.1, pr.1 i) + (1 - γ) * (∑ i ∈ j.1 \ j.2.1, pr.2 i) - (1 - γ) * (∑ i ∈ j.2.2, pr.2 i)
  have hLaff : ∀ j ∈ J, ∀ x ∈ K, ∀ y ∈ K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      L j (a • x + b • y) = a * L j x + b * L j y := by
    intro j _ x _ y _ a b _ _ _
    change γ * (∑ i ∈ j.1, (a * x.1 i + b * y.1 i)) +
        (1 - γ) * (∑ i ∈ j.1 \ j.2.1, (a * x.2 i + b * y.2 i)) -
        (1 - γ) * (∑ i ∈ j.2.2, (a * x.2 i + b * y.2 i)) =
      a * (γ * (∑ i ∈ j.1, x.1 i) + (1 - γ) * (∑ i ∈ j.1 \ j.2.1, x.2 i) - (1 - γ) * (∑ i ∈ j.2.2, x.2 i)) +
      b * (γ * (∑ i ∈ j.1, y.1 i) + (1 - γ) * (∑ i ∈ j.1 \ j.2.1, y.2 i) - (1 - γ) * (∑ i ∈ j.2.2, y.2 i))
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hLcont : ∀ j ∈ J, ContinuousOn (L j) K := by
    intro j _
    have hsum1 : ∀ S : Finset (Fin n), Continuous (fun pr : E => ∑ i ∈ S, pr.1 i) := by
      intro S; induction S using Finset.cons_induction with
      | empty => simp; exact continuous_const
      | cons a s ha ih => simp_rw [Finset.sum_cons]; exact ((continuous_apply a).comp continuous_fst).add ih
    have hsum2 : ∀ S : Finset (Fin n), Continuous (fun pr : E => ∑ i ∈ S, pr.2 i) := by
      intro S; induction S using Finset.cons_induction with
      | empty => simp; exact continuous_const
      | cons a s ha ih => simp_rw [Finset.sum_cons]; exact ((continuous_apply a).comp continuous_snd).add ih
    exact (((continuous_const.mul (hsum1 j.1)).add
      (continuous_const.mul (hsum2 (j.1 \ j.2.1)))).sub
      (continuous_const.mul (hsum2 j.2.2))).continuousOn
  have hinfEq : ∀ pr : E, J.inf' hJne (fun j => L j pr) = fbsPrimalObj B_fam hB k γ pr.1 pr.2 := by
    intro ⟨p, r⟩
    apply le_antisymm
    · obtain ⟨B0, hB0, hBeq⟩ := Finset.exists_mem_eq_inf' hB
        (fun B => γ * (∑ i ∈ B, p i) + (1 - γ) * trimSum k r B)
      obtain ⟨SB0, hSB0, hSBeq⟩ := Finset.exists_mem_eq_inf' (powersetLe_nonempty k B0)
        (fun S => ∑ i ∈ B0 \ S, r i)
      obtain ⟨S00, hS00, hS0eq⟩ := Finset.exists_mem_eq_sup'
        (powersetLe_nonempty k (Finset.univ : Finset (Fin n))) (fun S => ∑ i ∈ S, r i)
      have hj0 : (B0, SB0, S00) ∈ J := (hJmem _).mpr ⟨hB0, hSB0, hS00⟩
      calc
        J.inf' hJne (fun j => L j (p, r)) ≤ L (B0, SB0, S00) (p, r) := Finset.inf'_le _ hj0
        _ = fbsPrimalObj B_fam hB k γ p r := by
          unfold fbsPrimalObj; dsimp [L]; rw [hBeq]; unfold trimSum kyFanNorm; rw [hSBeq, hS0eq]
    · refine Finset.le_inf' hJne _ fun ⟨B, SB, S0⟩ hj => ?_
      rcases (hJmem _).mp hj with ⟨hBm, hSBm, hS0m⟩
      rcases mem_powersetLe.mp hSBm with ⟨hSBB, hSBc⟩
      have h1 : B_fam.inf' hB (fun B' => γ * (∑ i ∈ B', p i) + (1 - γ) * trimSum k r B') ≤
          γ * (∑ i ∈ B, p i) + (1 - γ) * (∑ i ∈ B \ SB, r i) :=
        le_trans (Finset.inf'_le _ hBm)
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (trimSum_le_sum_sdiff hSBB hSBc) h1γ))
      have h2 : (1 - γ) * (∑ i ∈ S0, r i) ≤ (1 - γ) * kyFanNorm k r :=
        mul_le_mul_of_nonneg_left (sum_le_kyFanNorm (mem_powersetLe.mp hS0m).2) h1γ
      unfold fbsPrimalObj; dsimp [L]; linarith
  obtain ⟨⟨pStar, rStar⟩, ν, hprStar, hνDist, hprMax, hminimax⟩ :=
    compact_convex_finset_minimax J hJne K hKc hKcomp hKne L hLaff hLcont
  -- Marginalize ν ∈ Δ(J) to (μ, α, β)
  let μ : Finset (Fin n) → ℝ := fun B => if B ∈ B_fam then ∑ j ∈ J.filter (fun x => x.1 = B), ν j else 0
  let α : Fin n → ℝ := fun i => ∑ j ∈ J.filter (fun x => i ∈ x.2.2), ν j
  let β : Finset (Fin n) → Fin n → ℝ := fun B i =>
    if μ B = 0 then 0 else (∑ j ∈ J.filter (fun x => x.1 = B ∧ i ∈ x.2.1), ν j) / μ B
  have hμDist : IsFinsetProbDist B_fam μ := by
    refine ⟨fun B hBm => ?_, fun B hBm => by simp [μ, hBm], ?_⟩
    · simp only [μ, hBm, ↓reduceIte]
      exact Finset.sum_nonneg fun j hj => hνDist.1 j (Finset.mem_filter.mp hj).1
    · calc
        ∑ B ∈ B_fam, μ B = ∑ B ∈ B_fam, ∑ j ∈ J.filter (fun x => x.1 = B), ν j :=
          Finset.sum_congr rfl fun B hBm => by simp [μ, hBm]
        _ = ∑ j ∈ J, ν j := Finset.sum_fiberwise_of_maps_to (fun j hj => ((hJmem j).mp hj).1) ν
        _ = 1 := hνDist.2.2
  have hαB : (∀ i, 0 ≤ α i ∧ α i ≤ 1) ∧ ∑ i : Fin n, α i ≤ (k : ℝ) := by
    refine ⟨fun i => ⟨Finset.sum_nonneg fun j hj => hνDist.1 j (Finset.mem_filter.mp hj).1, ?_⟩, ?_⟩
    · calc
        α i ≤ ∑ j ∈ J, ν j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun j hj _ => hνDist.1 j hj)
        _ = 1 := hνDist.2.2
    · calc
        ∑ i : Fin n, α i = ∑ i : Fin n, ∑ j ∈ J, if i ∈ j.2.2 then ν j else 0 :=
          Finset.sum_congr rfl fun i _ => Finset.sum_filter _ _
        _ = ∑ j ∈ J, ∑ i : Fin n, if i ∈ j.2.2 then ν j else 0 := Finset.sum_comm
        _ = ∑ j ∈ J, (j.2.2.card : ℝ) * ν j :=
          Finset.sum_congr rfl fun j _ => by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hf : (Finset.univ : Finset (Fin n)).filter (fun i => i ∈ j.2.2) = j.2.2 := by
              ext i; simp
            rw [hf]
        _ ≤ ∑ j ∈ J, (k : ℝ) * ν j := Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_powersetLe.mp ((hJmem j).mp hj).2.2).2)
            (hνDist.1 j hj)
        _ = (k : ℝ) := by rw [← Finset.mul_sum, hνDist.2.2, mul_one]
  have hβB : ∀ B ∈ B_fam, (∀ i ∈ B, 0 ≤ β B i ∧ β B i ≤ 1) ∧ ∑ i ∈ B, β B i ≤ (k : ℝ) := by
    intro B hBm
    by_cases hμ0 : μ B = 0
    · refine ⟨fun i _ => by simp [β, hμ0], ?_⟩
      simp [β, hμ0]
    · have hμpos : 0 < μ B := lt_of_le_of_ne (hμDist.1 B hBm) (Ne.symm hμ0)
      have hμeq : μ B = ∑ j ∈ J.filter (fun x => x.1 = B), ν j := by simp [μ, hBm]
      refine ⟨fun i _ => ⟨?_, ?_⟩, ?_⟩
      · simp only [β, hμ0, ↓reduceIte]
        exact div_nonneg (Finset.sum_nonneg fun j hj => hνDist.1 j (Finset.mem_filter.mp hj).1)
          (le_of_lt hμpos)
      · simp only [β, hμ0, ↓reduceIte]
        rw [div_le_one hμpos, hμeq]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj => by simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.1⟩)
          (fun j hj _ => hνDist.1 j (Finset.mem_filter.mp hj).1)
      · simp only [β, hμ0, ↓reduceIte]
        rw [← Finset.sum_div, div_le_iff₀ hμpos]
        calc
          ∑ i ∈ B, ∑ j ∈ J.filter (fun x => x.1 = B ∧ i ∈ x.2.1), ν j
              = ∑ i ∈ B, ∑ j ∈ J.filter (fun x => x.1 = B), if i ∈ j.2.1 then ν j else 0 :=
            Finset.sum_congr rfl fun i _ => by
              rw [Finset.sum_filter, Finset.sum_filter]
              refine Finset.sum_congr rfl fun j _ => by by_cases h1 : j.1 = B <;> simp [h1]
          _ = ∑ j ∈ J.filter (fun x => x.1 = B), ∑ i ∈ B, if i ∈ j.2.1 then ν j else 0 :=
            Finset.sum_comm
          _ = ∑ j ∈ J.filter (fun x => x.1 = B), (j.2.1.card : ℝ) * ν j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjJ : j ∈ J := (Finset.mem_filter.mp hj).1
            have hj1 : j.1 = B := (Finset.mem_filter.mp hj).2
            have hsub : j.2.1 ⊆ B := hj1 ▸ (mem_powersetLe.mp ((hJmem j).mp hjJ).2.1).1
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            congr 2
            have : B.filter (fun i => i ∈ j.2.1) = j.2.1 := by
              ext i; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
            rw [this]
          _ ≤ ∑ j ∈ J.filter (fun x => x.1 = B), (k : ℝ) * ν j :=
            Finset.sum_le_sum fun j hj =>
              mul_le_mul_of_nonneg_right
                (by exact_mod_cast (mem_powersetLe.mp ((hJmem j).mp (Finset.mem_filter.mp hj).1).2.1).2)
                (hνDist.1 j (Finset.mem_filter.mp hj).1)
          _ = (k : ℝ) * μ B := by rw [← Finset.mul_sum, hμeq]
  have hdFeas : FBSDualFeasible B_fam k μ α β := ⟨hμDist, hαB.1, hαB.2, hβB⟩
  -- Key marginalization identity for every coordinate i0
  have hmarg : ∀ i0 : Fin n,
      ∑ B ∈ B_fam.filter (fun B => i0 ∈ B), μ B * (1 - β B i0) =
        ∑ j ∈ J.filter (fun x => i0 ∈ x.1 \ x.2.1), ν j := by
    intro i0
    have hterm : ∀ B ∈ B_fam.filter (fun B => i0 ∈ B),
        μ B * (1 - β B i0) = ∑ j ∈ J.filter (fun x => x.1 = B ∧ i0 ∈ x.1 \ x.2.1), ν j := by
      intro B hBf
      have hBm : B ∈ B_fam := (Finset.mem_filter.mp hBf).1
      have hiB : i0 ∈ B := (Finset.mem_filter.mp hBf).2
      have hμeq : μ B = ∑ j ∈ J.filter (fun x => x.1 = B), ν j := by simp [μ, hBm]
      by_cases hμ0 : μ B = 0
      · have hall : ∀ j ∈ J.filter (fun x => x.1 = B), ν j = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j hj =>
            hνDist.1 j (Finset.mem_filter.mp hj).1).mp (hμeq.symm.trans hμ0)
        rw [hμ0, zero_mul]
        symm
        refine Finset.sum_eq_zero fun j hj => hall j ?_
        simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.1⟩
      · have hmul : μ B * (1 - β B i0) =
            μ B - ∑ j ∈ J.filter (fun x => x.1 = B ∧ i0 ∈ x.2.1), ν j := by
          simp only [β, hμ0, ↓reduceIte]; field_simp
        rw [hmul, hμeq]
        have hpart := (Finset.sum_filter_add_sum_filter_not (J.filter (fun x => x.1 = B))
          (fun x => i0 ∈ x.2.1) ν)
        have h1 : (J.filter (fun x => x.1 = B)).filter (fun x => i0 ∈ x.2.1) =
            J.filter (fun x => x.1 = B ∧ i0 ∈ x.2.1) := by ext x; simp [and_assoc]
        have h2 : (J.filter (fun x => x.1 = B)).filter (fun x => ¬i0 ∈ x.2.1) =
            J.filter (fun x => x.1 = B ∧ i0 ∈ x.1 \ x.2.1) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨hxJ, hx1⟩, hnot⟩; exact ⟨hxJ, hx1, hx1 ▸ hiB, hnot⟩
          · rintro ⟨hxJ, hx1, _, hnot⟩; exact ⟨⟨hxJ, hx1⟩, hnot⟩
        rw [h1, h2] at hpart
        linarith
    rw [Finset.sum_congr rfl hterm]
    calc
      ∑ B ∈ B_fam.filter (fun B => i0 ∈ B),
          ∑ j ∈ J.filter (fun x => x.1 = B ∧ i0 ∈ x.1 \ x.2.1), ν j
          = ∑ B ∈ B_fam.filter (fun B => i0 ∈ B),
              ∑ j ∈ (J.filter (fun x => i0 ∈ x.1 \ x.2.1)).filter (fun x => x.1 = B), ν j := by
            refine Finset.sum_congr rfl fun B _ => Finset.sum_congr ?_ fun _ _ => rfl
            ext x; simp only [Finset.mem_filter]; tauto
      _ = ∑ j ∈ J.filter (fun x => i0 ∈ x.1 \ x.2.1), ν j :=
        Finset.sum_fiberwise_of_maps_to
          (fun j hj => by
            rcases Finset.mem_filter.mp hj with ⟨hjJ, hji⟩
            exact Finset.mem_filter.mpr ⟨((hJmem j).mp hjJ).1, (Finset.mem_sdiff.mp hji).1⟩) ν
  have hmargP : ∀ i0 : Fin n,
      ∑ B ∈ B_fam.filter (fun B => i0 ∈ B), μ B =
        ∑ j ∈ J.filter (fun x => i0 ∈ x.1), ν j := by
    intro i0
    calc
      ∑ B ∈ B_fam.filter (fun B => i0 ∈ B), μ B
          = ∑ B ∈ B_fam.filter (fun B => i0 ∈ B),
              ∑ j ∈ (J.filter (fun x => i0 ∈ x.1)).filter (fun x => x.1 = B), ν j := by
            refine Finset.sum_congr rfl fun B hBf => ?_
            have hBm : B ∈ B_fam := (Finset.mem_filter.mp hBf).1
            have hiB : i0 ∈ B := (Finset.mem_filter.mp hBf).2
            simp only [μ, hBm, ↓reduceIte]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext x; simp only [Finset.mem_filter]; constructor
            · rintro ⟨hxJ, hx1⟩; exact ⟨⟨hxJ, hx1 ▸ hiB⟩, hx1⟩
            · rintro ⟨⟨hxJ, _⟩, hx1⟩; exact ⟨hxJ, hx1⟩
      _ = ∑ j ∈ J.filter (fun x => i0 ∈ x.1), ν j :=
        Finset.sum_fiberwise_of_maps_to
          (fun j hj => by
            rcases Finset.mem_filter.mp hj with ⟨hjJ, hji⟩
            exact Finset.mem_filter.mpr ⟨((hJmem j).mp hjJ).1, hji⟩) ν
  -- Evaluate minimax bound at extreme points (e_{i0}, e_{i0}) and (e_{i0}, 0)
  have hdualLe : fbsDualObj hn B_fam γ μ α β ≤ fbsPrimalObj B_fam hB k γ pStar rStar := by
    unfold fbsDualObj
    refine Finset.sup'_le _ _ fun i0 _ => ?_
    set diff := (∑ B ∈ B_fam.filter (fun B => i0 ∈ B), μ B * (1 - β B i0)) - α i0
    let p0 : Fin n → ℝ := Pi.single i0 1
    let r0 : Fin n → ℝ := if 0 ≤ diff then Pi.single i0 1 else 0
    have hpr0 : (p0, r0) ∈ K := by
      refine ⟨⟨fun i => ?_, by simp [p0]⟩, fun i => ?_⟩
      · by_cases hi : i = i0 <;> simp [p0, hi]
      · by_cases hpos : 0 ≤ diff
        · by_cases hi : i = i0 <;> simp [r0, p0, hpos, hi]
        · by_cases hi : i = i0 <;> simp [r0, p0, hpos, hi]
    have hbd := hminimax (p0, r0) hpr0
    rw [hinfEq (pStar, rStar)] at hbd
    have hEval : ∑ j ∈ J, ν j * L j (p0, r0) = fbsDualCoord B_fam γ μ α β i0 := by
      have hsumP : ∑ j ∈ J, ν j * (∑ i ∈ j.1, p0 i) = ∑ B ∈ B_fam.filter (fun B => i0 ∈ B), μ B := by
        rw [hmargP i0, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i0 ∈ j.1 <;> simp [p0, Pi.single_apply, h]
      by_cases hpos : 0 ≤ diff
      · have hr0eq : r0 = Pi.single i0 1 := by simp [r0, hpos]
        have hsumR1 : ∑ j ∈ J, ν j * (∑ i ∈ j.1 \ j.2.1, r0 i) =
            ∑ B ∈ B_fam.filter (fun B => i0 ∈ B), μ B * (1 - β B i0) := by
          rw [hmarg i0, Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : i0 ∈ j.1 \ j.2.1 <;> simp [hr0eq, Pi.single_apply, h]
        have hsumR2 : ∑ j ∈ J, ν j * (∑ i ∈ j.2.2, r0 i) = α i0 := by
          dsimp [α]; rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : i0 ∈ j.2.2 <;> simp [hr0eq, Pi.single_apply, h]
        have hLexp : ∑ j ∈ J, ν j * L j (p0, r0) =
            γ * (∑ j ∈ J, ν j * ∑ i ∈ j.1, p0 i) +
              (1 - γ) * (∑ j ∈ J, ν j * ∑ i ∈ j.1 \ j.2.1, r0 i) -
              (1 - γ) * (∑ j ∈ J, ν j * ∑ i ∈ j.2.2, r0 i) := by
          simp_rw [L, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> [congr 1; skip] <;> refine Finset.sum_congr rfl fun j _ => by ring
        rw [hLexp, hsumP, hsumR1, hsumR2]
        unfold fbsDualCoord; rw [max_eq_right hpos]; dsimp [diff]; ring
      · have hr0eq : r0 = 0 := by simp [r0, hpos]
        have hLexp : ∑ j ∈ J, ν j * L j (p0, r0) = γ * (∑ j ∈ J, ν j * ∑ i ∈ j.1, p0 i) := by
          simp_rw [L, hr0eq, Pi.zero_apply, Finset.sum_const_zero, mul_zero, add_zero, sub_zero,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hLexp, hsumP]
        unfold fbsDualCoord; rw [max_eq_left (le_of_not_ge hpos)]; ring
    linarith
  have hweak := fbs_weak_duality hn B_fam hB γ hγ0 hγ1 pStar rStar hprStar μ α β hdFeas
  refine ⟨pStar, rStar, μ, α, β, hprStar, hdFeas, le_antisymm hweak hdualLe, fun p r hpr => ?_⟩
  simpa [hinfEq] using hprMax (p, r) hpr

/-- Exact `O(Mn)` lifted LP equivalence (`MainTheorem4Spec (4a-ii)`). -/
theorem lifted_fbs_lp_equiv {n k : ℕ} (B_fam : Finset (Finset (Fin n))) (hB : B_fam.Nonempty)
    (γ : ℝ) (hn : 0 < n) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∃ (pStar rStar : Fin n → ℝ) (tStar τStar : ℝ) (sStar : Fin n → ℝ)
      (σStar : Finset (Fin n) → ℝ) (ηStar : Finset (Fin n) → Fin n → ℝ),
      FBSPrimalFeasible pStar rStar ∧
      LiftedFBSLPFeasible B_fam k γ tStar pStar rStar τStar sStar σStar ηStar ∧
      liftedFBSLPObj k γ tStar τStar sStar = fbsPrimalObj B_fam hB k γ pStar rStar ∧
      (∀ (t τ : ℝ) (p r s : Fin n → ℝ) (σ : Finset (Fin n) → ℝ) (η : Finset (Fin n) → Fin n → ℝ),
        LiftedFBSLPFeasible B_fam k γ t p r τ s σ η →
        liftedFBSLPObj k γ t τ s ≤ fbsPrimalObj B_fam hB k γ pStar rStar) ∧
      (∀ (p r : Fin n → ℝ), FBSPrimalFeasible p r →
        fbsPrimalObj B_fam hB k γ p r ≤ fbsPrimalObj B_fam hB k γ pStar rStar) := by
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  obtain ⟨pStar, rStar, _, _, _, hprStar, _, _, hprMax⟩ := fbs_strong_duality hn B_fam hB γ hγ0 hγ1
  obtain ⟨τStar, sStar, hτ0, hs0, hdom, hkfEq⟩ :=
    kyFanNorm_variational_attained k rStar (fun i => (hprStar.2 i).1)
  choose σStar ηStar hσ0 hη htrimEq using fun B : Finset (Fin n) =>
    trimSum_variational_attained k rStar B (fun i => (hprStar.2 i).1)
  set tStar : ℝ := B_fam.inf' hB (fun B => γ * (∑ i ∈ B, pStar i) + (1 - γ) * trimSum k rStar B)
  refine ⟨pStar, rStar, tStar, τStar, sStar, σStar, ηStar, hprStar, ?_, ?_, ?_, hprMax⟩
  · refine ⟨hprStar, hτ0, hs0, hdom, fun B hBm => ⟨hσ0 B, hη B, ?_⟩⟩
    rw [htrimEq B]
    exact Finset.inf'_le (f := fun B' => γ * (∑ i ∈ B', pStar i) + (1 - γ) * trimSum k rStar B') hBm
  · unfold liftedFBSLPObj fbsPrimalObj; rw [hkfEq]
  · intro t τ p r s σ η hfeas
    have h1 : t ≤ B_fam.inf' hB (fun B => γ * (∑ i ∈ B, p i) + (1 - γ) * trimSum k r B) := by
      refine Finset.le_inf' hB _ fun B hBm => ?_
      rcases hfeas.2.2.2.2 B hBm with ⟨hσB, hηB, htB⟩
      have htr := variational_le_trimSum (k := k) hσB (fun i hi => ⟨(hηB i hi).2.1, (hηB i hi).2.2⟩)
      linarith [mul_le_mul_of_nonneg_left htr h1γ]
    have h2 : kyFanNorm k r ≤ (k : ℝ) * τ + ∑ i : Fin n, s i :=
      kyFanNorm_le_variational hfeas.2.1 hfeas.2.2.1 hfeas.2.2.2.1
    have hle : liftedFBSLPObj k γ t τ s ≤ fbsPrimalObj B_fam hB k γ p r := by
      unfold liftedFBSLPObj fbsPrimalObj
      linarith [mul_le_mul_of_nonneg_left h2 h1γ]
    exact le_trans hle (hprMax p r hfeas.1)

/-- `k = 0` recovery of `A3 Def. 3.3–3.4` (`FoundationSpec (F1)`). -/
theorem fbs_k0_recovery {n : ℕ} (hn : 0 < n) (B_fam : Finset (Finset (Fin n)))
    (hB : B_fam.Nonempty) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∃ (p : Fin n → ℝ) (μ : Finset (Fin n) → ℝ),
      IsProbDist p ∧ IsFinsetProbDist B_fam μ ∧
      (∀ p' : Fin n → ℝ, IsProbDist p' →
        B_fam.inf' hB (fun B => ∑ i ∈ B, p' i) ≤ B_fam.inf' hB (fun B => ∑ i ∈ B, p i)) ∧
      (∀ μ' : Finset (Fin n) → ℝ, IsFinsetProbDist B_fam μ' →
        B_fam.inf' hB (fun B => ∑ i ∈ B, p i) ≤
          (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
            (fun i => ∑ B ∈ B_fam.filter (fun B => i ∈ B), μ' B)) ∧
      B_fam.inf' hB (fun B => ∑ i ∈ B, p i) =
        (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun i => ∑ B ∈ B_fam.filter (fun B => i ∈ B), μ B) ∧
      fbsPrimalObj B_fam hB 0 γ p p = B_fam.inf' hB (fun B => ∑ i ∈ B, p i) := by
  have hkf0 : ∀ r : Fin n → ℝ, kyFanNorm 0 r = 0 := by
    intro r
    unfold kyFanNorm
    have h0 : powersetLe 0 (Finset.univ : Finset (Fin n)) = {∅} := by
      ext S; simp [powersetLe]
    simp [h0]
  have htr0 : ∀ (r : Fin n → ℝ) (B : Finset (Fin n)), trimSum 0 r B = ∑ i ∈ B, r i := by
    intro r B
    unfold trimSum
    have h0 : powersetLe 0 B = {∅} := by
      ext S
      simp only [powersetLe, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton,
        Nat.le_zero, Finset.card_eq_zero]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ Finset.empty_subset B, h⟩⟩
    simp [h0]
  have hobj0 : ∀ p : Fin n → ℝ, fbsPrimalObj B_fam hB 0 γ p p = B_fam.inf' hB (fun B => ∑ i ∈ B, p i) := by
    intro p
    unfold fbsPrimalObj
    simp only [hkf0, htr0, mul_zero, sub_zero]
    congr 1; ext B; ring
  obtain ⟨pStar, rStar, μStar, αStar, βStar, hpr, hd, hEq, hmax⟩ :=
    fbs_strong_duality (k := 0) hn B_fam hB γ hγ0 hγ1
  have hα0 : ∀ i, αStar i = 0 := by
    have hle0 : ∑ j : Fin n, αStar j ≤ 0 := le_trans hd.2.2.1 (by norm_num)
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => (hd.2.1 j).1).mp
      (le_antisymm hle0 (Finset.sum_nonneg fun j _ => (hd.2.1 j).1)) i (Finset.mem_univ i)
  have hβ0 : ∀ B ∈ B_fam, ∀ i ∈ B, βStar B i = 0 := by
    intro B hBm i hi
    have hle0 : ∑ j ∈ B, βStar B j ≤ 0 := le_trans (hd.2.2.2 B hBm).2 (by norm_num)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j hj => ((hd.2.2.2 B hBm).1 j hj).1).mp
      (le_antisymm hle0 (Finset.sum_nonneg fun j hj => ((hd.2.2.2 B hBm).1 j hj).1)) i hi
  have hdualEq : ∀ (μ' : Finset (Fin n) → ℝ), IsFinsetProbDist B_fam μ' →
      fbsDualObj hn B_fam γ μ' (fun _ => 0) (fun _ _ => 0) =
        (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun i => ∑ B ∈ B_fam.filter (fun B => i ∈ B), μ' B) := by
    intro μ' hμ'
    unfold fbsDualObj fbsDualCoord
    congr 1; ext i
    have hnn : 0 ≤ ∑ B ∈ B_fam.filter (fun B => i ∈ B), μ' B :=
      Finset.sum_nonneg fun B hBf => hμ'.1 B (Finset.mem_filter.mp hBf).1
    simp [sub_zero, mul_one, max_eq_right hnn]
    ring
  have hdualStar : fbsDualObj hn B_fam γ μStar αStar βStar =
      (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i => ∑ B ∈ B_fam.filter (fun B => i ∈ B), μStar B) := by
    rw [← hdualEq μStar hd.1]
    unfold fbsDualObj fbsDualCoord
    congr 1; ext i
    have hsub : ∑ B ∈ B_fam.filter (fun B => i ∈ B), μStar B * (1 - βStar B i) =
        ∑ B ∈ B_fam.filter (fun B => i ∈ B), μStar B * (1 - 0) :=
      Finset.sum_congr rfl fun B hBf => by
        rw [hβ0 B (Finset.mem_filter.mp hBf).1 i (Finset.mem_filter.mp hBf).2]
    rw [hsub, hα0 i]
  have hpp : FBSPrimalFeasible pStar pStar := ⟨hpr.1, fun i => ⟨hpr.1.1 i, le_rfl⟩⟩
  have hrp_le : fbsPrimalObj B_fam hB 0 γ pStar rStar ≤ fbsPrimalObj B_fam hB 0 γ pStar pStar := by
    unfold fbsPrimalObj
    simp only [hkf0, htr0, mul_zero, sub_zero]
    refine Finset.le_inf' hB _ fun B hBm => le_trans (Finset.inf'_le _ hBm) ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => (hpr.2 i).2) (sub_nonneg.mpr hγ1))
  have hppEq : fbsPrimalObj B_fam hB 0 γ pStar pStar = fbsPrimalObj B_fam hB 0 γ pStar rStar :=
    le_antisymm (hmax pStar pStar hpp) hrp_le
  refine ⟨pStar, μStar, hpr.1, hd.1, ?_, ?_, ?_, hobj0 pStar⟩
  · intro p' hp'
    rw [← hobj0 p', ← hobj0 pStar, hppEq]
    exact hmax p' p' ⟨hp', fun i => ⟨hp'.1 i, le_rfl⟩⟩
  · intro μ' hμ'
    rw [← hobj0 pStar, ← hdualEq μ' hμ']
    exact fbs_weak_duality hn B_fam hB γ hγ0 hγ1 pStar pStar hpp μ' (fun _ => 0) (fun _ _ => 0)
      ⟨hμ', fun _ => ⟨le_rfl, zero_le_one⟩, by simp, fun _ _ => ⟨fun _ _ => ⟨le_rfl, zero_le_one⟩, by simp⟩⟩
  · rw [← hobj0 pStar, hppEq, hEq, hdualStar]

/-! ### 4. Exact 1-Query Randomized PVG Reduction & Realization (`MainTheorem1Spec (1b-ii)`) -/

lemma bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

lemma oracleTree_depth0_const {n : ℕ} (T : OracleTree n) (hV : T.Valid) (hd : T.queryDepth = 0) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ ∀ (γ : ℝ) (x : BitVecN n) (S : Finset (Fin n)), T.accProb γ x S = c := by
  induction T with
  | mk op k ih =>
    cases op with
    | leaf p => exact ⟨p, hV.1, hV.2, fun _ _ _ => rfl⟩
    | query i => simp [OracleTree.queryDepth] at hd
    | chance m w =>
      have hdAll : ∀ j : Fin m, OracleTree.queryDepth (k j) = 0 := fun j =>
        Nat.le_zero.mp (le_trans (Finset.le_sup (f := fun j => OracleTree.queryDepth (k j))
          (Finset.mem_univ j)) (le_of_eq hd))
      choose c hc0 hc1 hceq using fun j : Fin m => ih j (hV.2.2 j) (hdAll j)
      refine ⟨∑ j : Fin m, w j * c j,
        Finset.sum_nonneg fun j _ => mul_nonneg (hV.1 j) (hc0 j), ?_, fun γ x S => ?_⟩
      · calc
          ∑ j : Fin m, w j * c j ≤ ∑ j : Fin m, w j * 1 :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc1 j) (hV.1 j)
          _ = 1 := by simp [hV.2.1]
      · simp only [OracleTree.accProb]
        exact Finset.sum_congr rfl fun j _ => by rw [hceq j]

lemma oracleTree_depth1_form {n : ℕ} (T : OracleTree n) (z : BitVecN n)
    (hV : T.Valid) (hd : T.queryDepth ≤ 1) :
    ∃ (p0 : ℝ) (p : Fin n → ℝ) (c0 : ℝ) (gM gD bM bD : Fin n → ℝ),
      0 ≤ p0 ∧ (∀ i, 0 ≤ p i) ∧ p0 + ∑ i : Fin n, p i = 1 ∧
      0 ≤ c0 ∧ c0 ≤ 1 ∧
      (∀ i, 0 ≤ gM i ∧ gM i ≤ 1 ∧ 0 ≤ gD i ∧ gD i ≤ 1 ∧
            0 ≤ bM i ∧ bM i ≤ 1 ∧ 0 ≤ bD i ∧ bD i ≤ 1) ∧
      ∀ (γ : ℝ) (x : BitVecN n) (S : Finset (Fin n)),
        T.accProb γ x S = p0 * c0 + ∑ i : Fin n, p i *
          (γ * (if x i = z i then gM i else gD i) +
           (1 - γ) * (if xorSet x S i = z i then bM i else bD i)) := by
  induction T with
  | mk op k ih =>
    cases op with
    | leaf c =>
      refine ⟨1, 0, c, 0, 0, 0, 0, zero_le_one, fun _ => le_rfl, by simp, hV.1, hV.2,
        fun _ => ⟨le_rfl, zero_le_one, le_rfl, zero_le_one, le_rfl, zero_le_one, le_rfl, zero_le_one⟩,
        fun _ _ _ => by simp [OracleTree.accProb]⟩
    | query i0 =>
      have hd0 : ∀ o : Bool × Bool, OracleTree.queryDepth (k o) = 0 := by
        intro o
        simp only [OracleTree.queryDepth] at hd
        rcases o with ⟨e, b⟩
        cases e <;> cases b <;> omega
      obtain ⟨cGM, hcGM0, hcGM1, hcGMeq⟩ := oracleTree_depth0_const (k (true, z i0)) (hV _) (hd0 _)
      obtain ⟨cGD, hcGD0, hcGD1, hcGDeq⟩ := oracleTree_depth0_const (k (true, !z i0)) (hV _) (hd0 _)
      obtain ⟨cBM, hcBM0, hcBM1, hcBMeq⟩ := oracleTree_depth0_const (k (false, z i0)) (hV _) (hd0 _)
      obtain ⟨cBD, hcBD0, hcBD1, hcBDeq⟩ := oracleTree_depth0_const (k (false, !z i0)) (hV _) (hd0 _)
      refine ⟨0, Pi.single i0 1, 0, fun _ => cGM, fun _ => cGD, fun _ => cBM, fun _ => cBD,
        le_rfl, fun i => by by_cases hi : i = i0 <;> simp [hi], by simp, le_rfl, zero_le_one,
        fun _ => ⟨hcGM0, hcGM1, hcGD0, hcGD1, hcBM0, hcBM1, hcBD0, hcBD1⟩, fun γ x S => ?_⟩
      simp only [zero_mul, zero_add, OracleTree.accProb]
      rw [Finset.sum_eq_single i0]
      · simp only [Pi.single_eq_same, one_mul]
        congr 1
        · congr 1
          by_cases hx : x i0 = z i0
          · simp only [hx, ↓reduceIte]; exact hcGMeq γ x S
          · have hxn : x i0 = !z i0 := bool_eq_not_of_ne hx
            simp only [hx, ↓reduceIte]; rw [hxn]; exact hcGDeq γ x S
        · congr 1
          by_cases hx : xorSet x S i0 = z i0
          · simp only [hx, ↓reduceIte]; exact hcBMeq γ x S
          · have hxn : xorSet x S i0 = !z i0 := bool_eq_not_of_ne hx
            simp only [hx, ↓reduceIte]; rw [hxn]; exact hcBDeq γ x S
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ i0) h
    | chance m w =>
      have hdAll : ∀ j : Fin m, OracleTree.queryDepth (k j) ≤ 1 := fun j =>
        le_trans (Finset.le_sup (f := fun j => OracleTree.queryDepth (k j)) (Finset.mem_univ j)) hd
      choose p0j pj c0j gMj gDj bMj bDj hp0j hpj hsumj hc0j0 hc0j1 hbdj heqj using
        fun j : Fin m => ih j (hV.2.2 j) (hdAll j)
      let p0 : ℝ := ∑ j : Fin m, w j * p0j j
      let p : Fin n → ℝ := fun i => ∑ j : Fin m, w j * pj j i
      let c0 : ℝ := if p0 = 0 then 0 else (∑ j : Fin m, w j * p0j j * c0j j) / p0
      let gM : Fin n → ℝ := fun i => if p i = 0 then 0 else (∑ j : Fin m, w j * pj j i * gMj j i) / p i
      let gD : Fin n → ℝ := fun i => if p i = 0 then 0 else (∑ j : Fin m, w j * pj j i * gDj j i) / p i
      let bM : Fin n → ℝ := fun i => if p i = 0 then 0 else (∑ j : Fin m, w j * pj j i * bMj j i) / p i
      let bD : Fin n → ℝ := fun i => if p i = 0 then 0 else (∑ j : Fin m, w j * pj j i * bDj j i) / p i
      have hp0nn : 0 ≤ p0 := Finset.sum_nonneg fun j _ => mul_nonneg (hV.1 j) (hp0j j)
      have hpnn : ∀ i, 0 ≤ p i := fun i => Finset.sum_nonneg fun j _ => mul_nonneg (hV.1 j) (hpj j i)
      have havg : ∀ (a u : Fin m → ℝ), (∀ j, 0 ≤ a j) → (∀ j, 0 ≤ u j ∧ u j ≤ 1) →
          let A := ∑ j : Fin m, a j
          let v := if A = 0 then 0 else (∑ j : Fin m, a j * u j) / A
          0 ≤ v ∧ v ≤ 1 ∧ A * v = ∑ j : Fin m, a j * u j := by
        intro a u ha hu
        dsimp only
        by_cases hA : ∑ j : Fin m, a j = 0
        · have hall : ∀ j : Fin m, a j = 0 := fun j =>
            (Finset.sum_eq_zero_iff_of_nonneg fun l _ => ha l).mp hA j (Finset.mem_univ j)
          simp [hall]
        · have hApos : 0 < ∑ j : Fin m, a j :=
            lt_of_le_of_ne (Finset.sum_nonneg fun j _ => ha j) (Ne.symm hA)
          simp only [hA, ↓reduceIte]
          refine ⟨div_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (hu j).1) (le_of_lt hApos),
            (div_le_one hApos).mpr (Finset.sum_le_sum fun j _ => by
              simpa using mul_le_mul_of_nonneg_left (hu j).2 (ha j)), ?_⟩
          field_simp
      have hc0ok := havg (fun j => w j * p0j j) c0j (fun j => mul_nonneg (hV.1 j) (hp0j j))
        (fun j => ⟨hc0j0 j, hc0j1 j⟩)
      have hgMok := fun i => havg (fun j => w j * pj j i) (fun j => gMj j i)
        (fun j => mul_nonneg (hV.1 j) (hpj j i)) (fun j => ⟨(hbdj j i).1, (hbdj j i).2.1⟩)
      have hgDok := fun i => havg (fun j => w j * pj j i) (fun j => gDj j i)
        (fun j => mul_nonneg (hV.1 j) (hpj j i)) (fun j => ⟨(hbdj j i).2.2.1, (hbdj j i).2.2.2.1⟩)
      have hbMok := fun i => havg (fun j => w j * pj j i) (fun j => bMj j i)
        (fun j => mul_nonneg (hV.1 j) (hpj j i)) (fun j => ⟨(hbdj j i).2.2.2.2.1, (hbdj j i).2.2.2.2.2.1⟩)
      have hbDok := fun i => havg (fun j => w j * pj j i) (fun j => bDj j i)
        (fun j => mul_nonneg (hV.1 j) (hpj j i)) (fun j => ⟨(hbdj j i).2.2.2.2.2.2.1, (hbdj j i).2.2.2.2.2.2.2⟩)
      refine ⟨p0, p, c0, gM, gD, bM, bD, hp0nn, hpnn, ?_, hc0ok.1, hc0ok.2.1,
        fun i => ⟨(hgMok i).1, (hgMok i).2.1, (hgDok i).1, (hgDok i).2.1,
                  (hbMok i).1, (hbMok i).2.1, (hbDok i).1, (hbDok i).2.1⟩, fun γ x S => ?_⟩
      · calc
          p0 + ∑ i : Fin n, p i = (∑ j : Fin m, w j * p0j j) + ∑ j : Fin m, ∑ i : Fin n, w j * pj j i := by
            congr 1; exact Finset.sum_comm
          _ = ∑ j : Fin m, w j * (p0j j + ∑ i : Fin n, pj j i) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by rw [mul_add, Finset.mul_sum]
          _ = 1 := by simp [hsumj, hV.2.1]
      · simp only [OracleTree.accProb]
        calc
          ∑ j : Fin m, w j * OracleTree.accProb γ x S (k j)
              = ∑ j : Fin m, w j * (p0j j * c0j j + ∑ i : Fin n, pj j i *
                  (γ * (if x i = z i then gMj j i else gDj j i) +
                   (1 - γ) * (if xorSet x S i = z i then bMj j i else bDj j i))) :=
            Finset.sum_congr rfl fun j _ => by rw [heqj j]
          _ = (∑ j : Fin m, w j * p0j j * c0j j) +
                ∑ i : Fin n, ∑ j : Fin m,
                  (γ * (if x i = z i then w j * pj j i * gMj j i else w j * pj j i * gDj j i) +
                   (1 - γ) * (if xorSet x S i = z i then w j * pj j i * bMj j i else w j * pj j i * bDj j i)) := by
            rw [Finset.sum_congr rfl (fun j _ => mul_add (w j) _ _), Finset.sum_add_distrib]
            congr 1
            · refine Finset.sum_congr rfl fun j _ => by ring
            · calc
                ∑ j : Fin m, w j * ∑ i : Fin n, pj j i *
                    (γ * (if x i = z i then gMj j i else gDj j i) +
                     (1 - γ) * (if xorSet x S i = z i then bMj j i else bDj j i))
                    = ∑ j : Fin m, ∑ i : Fin n, w j * (pj j i *
                        (γ * (if x i = z i then gMj j i else gDj j i) +
                         (1 - γ) * (if xorSet x S i = z i then bMj j i else bDj j i))) :=
                  Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
                _ = ∑ i : Fin n, ∑ j : Fin m, w j * (pj j i *
                        (γ * (if x i = z i then gMj j i else gDj j i) +
                         (1 - γ) * (if xorSet x S i = z i then bMj j i else bDj j i))) := Finset.sum_comm
                _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                  by_cases h1 : x i = z i <;> by_cases h2 : xorSet x S i = z i <;> simp [h1, h2] <;> ring
          _ = p0 * c0 + ∑ i : Fin n, p i *
                (γ * (if x i = z i then gM i else gD i) +
                 (1 - γ) * (if xorSet x S i = z i then bM i else bD i)) := by
            rw [← hc0ok.2.2]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases h1 : x i = z i <;> by_cases h2 : xorSet x S i = z i <;>
              simp only [h1, h2, ↓reduceIte, Finset.sum_add_distrib, ← Finset.mul_sum]
            · rw [← (hgMok i).2.2, ← (hbMok i).2.2]; ring
            · rw [← (hgMok i).2.2, ← (hbDok i).2.2]; ring
            · rw [← (hgDok i).2.2, ← (hbMok i).2.2]; ring
            · rw [← (hgDok i).2.2, ← (hbDok i).2.2]; ring

/-- Every valid 1-query randomized `OracleTree` reduces without loss to `FBSPrimalFeasible`. -/
theorem pvg_1query_le_fbs {n k : ℕ} (hn : 0 < n) (f : BitVecN n → Bool) (z : BitVecN n)
    (hB : (sensitiveBlocks f z).Nonempty) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (T : OracleTree n) (hV : T.Valid) (hd : T.queryDepth ≤ 1)
    (Δ : ℝ) (hgap : PVGAchievesGap (instancePromise f z) k γ T Δ) :
    ∃ p' r' : Fin n → ℝ, FBSPrimalFeasible p' r' ∧
      Δ ≤ fbsPrimalObj (sensitiveBlocks f z) hB k γ p' r' := by
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  obtain ⟨p0, p, c0, gM, gD, bM, bD, hp0, hp, hpsum, _, _, hbd, hform⟩ :=
    oracleTree_depth1_form T z hV hd
  obtain ⟨c, s, hcomp, hsound, hcs⟩ := hgap
  let rRaw : Fin n → ℝ := fun i => p i * (bM i - bD i)
  let r' : Fin n → ℝ := fun i => max (rRaw i) 0
  let p' : Fin n → ℝ := fun i => p i + if i = ⟨0, hn⟩ then p0 else 0
  have hprFeas : FBSPrimalFeasible p' r' := by
    refine ⟨⟨fun i => add_nonneg (hp i) (by split_ifs <;> [exact hp0; exact le_rfl]), ?_⟩, fun i => ?_⟩
    · rw [Finset.sum_add_distrib]; simp [hpsum, add_comm]
    · refine ⟨le_max_right _ _, max_le ?_ (add_nonneg (hp i) (by split_ifs <;> [exact hp0; exact le_rfl]))⟩
      have h1 : bM i - bD i ≤ 1 := by linarith [(hbd i).2.2.2.2.2.1, (hbd i).2.2.2.2.2.2.1]
      have h2 : rRaw i ≤ p i := by simpa [rRaw] using mul_le_mul_of_nonneg_left h1 (hp i)
      have h3 : p i ≤ p' i := by dsimp [p']; split_ifs <;> linarith
      exact le_trans h2 h3
  refine ⟨p', r', hprFeas, ?_⟩
  -- For any B ∈ sensitiveBlocks, SB ⊆ B (|SB| ≤ k), S0 (|S0| ≤ k), Δ ≤ γ p'(B) + (1-γ)(r'(B\SB) - r'(S0))
  have hpair : ∀ B ∈ sensitiveBlocks f z, ∀ SB ∈ powersetLe k B, ∀ S0 ∈ powersetLe k Finset.univ,
      Δ ≤ γ * (∑ i ∈ B, p' i) + (1 - γ) * (∑ i ∈ B \ SB, r' i) - (1 - γ) * (∑ i ∈ S0, r' i) := by
    intro B hBm SB hSBm S0 hS0m
    rcases mem_powersetLe.mp hSBm with ⟨hSBB, hSBc⟩
    have hS0c : S0.card ≤ k := (mem_powersetLe.mp hS0m).2
    let S0P : Finset (Fin n) := S0.filter (fun i => 0 ≤ rRaw i)
    have hS0Pc : S0P.card ≤ k := le_trans (Finset.card_filter_le _ _) hS0c
    have hz1 : z ∈ (instancePromise f z).D1 := Finset.mem_singleton_self z
    have hx0 : xorSet z B ∈ (instancePromise f z).D0 := by
      simp only [instancePromise, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.mem_filter.mp hBm).2
    have hcLe : c ≤ T.accProb γ z S0P := hcomp z hz1 S0P hS0Pc
    have hsGe : T.accProb γ (xorSet z B) SB ≤ s := hsound (xorSet z B) hx0 SB hSBc
    have hdiff : T.accProb γ z S0P - T.accProb γ (xorSet z B) SB =
        γ * (∑ i ∈ B, p i * (gM i - gD i)) +
          (1 - γ) * ((∑ i ∈ B \ SB, rRaw i) - ∑ i ∈ S0P, rRaw i) := by
      rw [hform γ z S0P, hform γ (xorSet z B) SB]
      have hterm : ∀ i : Fin n,
          p i * (γ * (if z i = z i then gM i else gD i) +
                 (1 - γ) * (if xorSet z S0P i = z i then bM i else bD i)) -
          p i * (γ * (if xorSet z B i = z i then gM i else gD i) +
                 (1 - γ) * (if xorSet (xorSet z B) SB i = z i then bM i else bD i)) =
          γ * (if i ∈ B then p i * (gM i - gD i) else 0) +
          (1 - γ) * ((if i ∈ B \ SB then rRaw i else 0) - (if i ∈ S0P then rRaw i else 0)) := by
        intro i
        have hx1 : (xorSet z S0P i = z i) ↔ i ∉ S0P := by
          unfold xorSet; by_cases h : i ∈ S0P <;> simp [h]
        have hx2 : (xorSet z B i = z i) ↔ i ∉ B := by
          unfold xorSet; by_cases h : i ∈ B <;> simp [h]
        have hx3 : (xorSet (xorSet z B) SB i = z i) ↔ i ∉ B \ SB := by
          unfold xorSet
          by_cases h1 : i ∈ B <;> by_cases h2 : i ∈ SB
          · simp [h1, h2]
          · simp [h1, h2]
          · exfalso; exact h1 (hSBB h2)
          · simp [h1, h2]
        by_cases hB1 : i ∈ B <;> by_cases hSB1 : i ∈ SB <;> by_cases hS01 : i ∈ S0P <;>
          simp [hx1, hx2, hx3, hB1, hSB1, hS01, rRaw] <;> ring
      have hsumDiff : (p0 * c0 + ∑ i : Fin n, p i * (γ * (if z i = z i then gM i else gD i) +
            (1 - γ) * (if xorSet z S0P i = z i then bM i else bD i))) -
          (p0 * c0 + ∑ i : Fin n, p i * (γ * (if xorSet z B i = z i then gM i else gD i) +
            (1 - γ) * (if xorSet (xorSet z B) SB i = z i then bM i else bD i))) =
          ∑ i : Fin n, (γ * (if i ∈ B then p i * (gM i - gD i) else 0) +
            (1 - γ) * ((if i ∈ B \ SB then rRaw i else 0) - (if i ∈ S0P then rRaw i else 0))) := by
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => hterm i
      rw [hsumDiff, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.sum_ite_mem]
      simp
    have h1 : ∑ i ∈ B, p i * (gM i - gD i) ≤ ∑ i ∈ B, p' i :=
      Finset.sum_le_sum fun i _ => by
        have hg : gM i - gD i ≤ 1 := by linarith [(hbd i).2.1, (hbd i).2.2.1]
        have hpi : p i ≤ p' i := by dsimp [p']; split_ifs <;> linarith
        exact le_trans (by simpa using mul_le_mul_of_nonneg_left hg (hp i)) hpi
    have h2 : ∑ i ∈ B \ SB, rRaw i ≤ ∑ i ∈ B \ SB, r' i :=
      Finset.sum_le_sum fun i _ => le_max_left _ _
    have h3 : ∑ i ∈ S0P, rRaw i = ∑ i ∈ S0, r' i := by
      dsimp [S0P, r']
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : 0 ≤ rRaw i
      · simp [h]
      · simp [h, max_eq_right (le_of_not_ge h)]
    have h4 := mul_le_mul_of_nonneg_left h1 hγ0
    have h5 := mul_le_mul_of_nonneg_left h2 h1γ
    have h6 : (1 - γ) * (∑ i ∈ B \ SB, rRaw i - ∑ i ∈ S0P, rRaw i) ≤
        (1 - γ) * (∑ i ∈ B \ SB, r' i) - (1 - γ) * (∑ i ∈ S0, r' i) := by
      rw [mul_sub, h3]; linarith
    linarith
  obtain ⟨S0, hS0m, hS0eq⟩ := Finset.exists_mem_eq_sup'
    (powersetLe_nonempty k (Finset.univ : Finset (Fin n))) (fun S => ∑ i ∈ S, r' i)
  unfold fbsPrimalObj kyFanNorm
  rw [hS0eq]
  have hinf : Δ + (1 - γ) * (∑ i ∈ S0, r' i) ≤
      (sensitiveBlocks f z).inf' hB (fun B => γ * (∑ i ∈ B, p' i) + (1 - γ) * trimSum k r' B) := by
    refine Finset.le_inf' hB _ fun B hBm => ?_
    obtain ⟨SB, hSBm, hSBeq⟩ := Finset.exists_mem_eq_inf' (powersetLe_nonempty k B)
      (fun S => ∑ i ∈ B \ S, r' i)
    unfold trimSum; rw [hSBeq]
    linarith [hpair B hBm SB hSBm S0 hS0m]
  linarith

/-- Explicit 1-query randomized PVG verifier attaining `fbsPrimalObj` for any `(p, r)`. -/
noncomputable def pvgVerifierOfPR {n : ℕ} (z : BitVecN n) (p r : Fin n → ℝ) : OracleTree n :=
  OracleTree.chance n p fun i =>
    OracleTree.query i fun o =>
      match o.1 with
      | true => OracleTree.leaf (if o.2 = z i then 1 else 0)
      | false => OracleTree.leaf (if o.2 = z i then (if p i = 0 then 0 else r i / p i) else 0)

theorem pvg_1query_realize {n k : ℕ} (f : BitVecN n → Bool) (z : BitVecN n)
    (hB : (sensitiveBlocks f z).Nonempty) (γ : ℝ) (_hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (p r : Fin n → ℝ) (hpr : FBSPrimalFeasible p r) :
    (pvgVerifierOfPR z p r).Valid ∧ (pvgVerifierOfPR z p r).queryDepth ≤ 1 ∧
      PVGAchievesGap (instancePromise f z) k γ (pvgVerifierOfPR z p r)
        (fbsPrimalObj (sensitiveBlocks f z) hB k γ p r) := by
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  have hr0 : ∀ i, 0 ≤ r i := fun i => (hpr.2 i).1
  have hrp : ∀ i, r i ≤ p i := fun i => (hpr.2 i).2
  have hV : (pvgVerifierOfPR z p r).Valid := by
    refine ⟨hpr.1.1, hpr.1.2, fun i o => ?_⟩
    rcases o with ⟨e, b⟩
    cases e
    · dsimp only [OracleTree.Valid]
      by_cases hb : b = z i
      · simp only [hb, ↓reduceIte]
        by_cases hp0 : p i = 0
        · simp [OracleTree.leaf, OracleTree.Valid, hp0]
        · have hppos : 0 < p i := lt_of_le_of_ne (hpr.1.1 i) (Ne.symm hp0)
          simp only [OracleTree.leaf, OracleTree.Valid, hp0, ↓reduceIte]
          exact ⟨div_nonneg (hr0 i) (le_of_lt hppos), (div_le_one hppos).mpr (hrp i)⟩
      · simp [OracleTree.leaf, OracleTree.Valid, hb]
    · dsimp only [OracleTree.Valid]
      by_cases hb : b = z i <;> simp [OracleTree.leaf, OracleTree.Valid, hb]
  have hd : (pvgVerifierOfPR z p r).queryDepth ≤ 1 := by
    simp only [pvgVerifierOfPR, OracleTree.chance, OracleTree.query, OracleTree.leaf,
      OracleTree.queryDepth]
    refine Finset.sup_le fun i _ => by simp
  have hprMul : ∀ i : Fin n, p i * (if p i = 0 then 0 else r i / p i) = r i := by
    intro i
    by_cases hp0 : p i = 0
    · have hr0i : r i = 0 := le_antisymm (hp0 ▸ hrp i) (hr0 i)
      simp [hp0, hr0i]
    · simp only [hp0, ↓reduceIte]; field_simp
  have hacc : ∀ (x : BitVecN n) (S : Finset (Fin n)),
      (pvgVerifierOfPR z p r).accProb γ x S =
        γ * (1 - ∑ i ∈ disagreeSet x z, p i) +
          (1 - γ) * ((∑ i : Fin n, r i) - ∑ i ∈ disagreeSet (xorSet x S) z, r i) := by
    intro x S
    simp only [pvgVerifierOfPR, OracleTree.chance, OracleTree.query, OracleTree.leaf,
      OracleTree.accProb]
    have h1 : ∀ i : Fin n, p i * (γ * (if x i = z i then (1 : ℝ) else 0) +
        (1 - γ) * (if xorSet x S i = z i then (if p i = 0 then 0 else r i / p i) else 0)) =
        γ * (p i - if i ∈ disagreeSet x z then p i else 0) +
        (1 - γ) * (r i - if i ∈ disagreeSet (xorSet x S) z then r i else 0) := by
      intro i
      by_cases h1 : x i = z i <;> by_cases h2 : xorSet x S i = z i <;>
        simp only [disagreeSet, Finset.mem_filter, Finset.mem_univ, true_and, h1, h2,
          not_true_eq_false, not_false_eq_true, ↓reduceIte, ne_eq, mul_add]
      · calc
          p i * (γ * 1) + p i * ((1 - γ) * if p i = 0 then 0 else r i / p i)
              = γ * (p i - 0) + (1 - γ) * (p i * (if p i = 0 then 0 else r i / p i) - 0) := by ring
          _ = γ * (p i - 0) + (1 - γ) * (r i - 0) := by rw [hprMul i]
      · ring
      · calc
          p i * (γ * 0) + p i * ((1 - γ) * if p i = 0 then 0 else r i / p i)
              = γ * (p i - p i) + (1 - γ) * (p i * (if p i = 0 then 0 else r i / p i) - 0) := by ring
          _ = γ * (p i - p i) + (1 - γ) * (r i - 0) := by rw [hprMul i]
      · ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_ite_mem, Finset.univ_inter, hpr.1.2]
  refine ⟨hV, hd, ?_⟩
  set c : ℝ := γ + (1 - γ) * ((∑ i : Fin n, r i) - kyFanNorm k r)
  set s : ℝ := γ + (1 - γ) * (∑ i : Fin n, r i) -
    (sensitiveBlocks f z).inf' hB (fun B => γ * (∑ i ∈ B, p i) + (1 - γ) * trimSum k r B)
  refine ⟨c, s, ?_, ?_, ?_⟩
  · intro v hv S hSc
    have hvz : v = z := Finset.mem_singleton.mp hv
    rw [hvz, hacc z S]
    have hdz : disagreeSet z z = ∅ := by ext i; simp [disagreeSet]
    have hds : disagreeSet (xorSet z S) z = S := by
      ext i; unfold xorSet disagreeSet; by_cases h : i ∈ S <;> simp [h]
    rw [hdz, hds, Finset.sum_empty, sub_zero, mul_one]
    have hkf : ∑ i ∈ S, r i ≤ kyFanNorm k r := sum_le_kyFanNorm hSc
    dsimp [c]; nlinarith
  · intro u hu S hSc
    set B : Finset (Fin n) := disagreeSet u z
    have huEq : u = xorSet z B := by
      funext i; unfold xorSet; by_cases h : u i = z i
      · simp [B, disagreeSet, h]
      · have hne : u i = !z i := bool_eq_not_of_ne h
        simp [B, disagreeSet, hne]
    have hBm : B ∈ sensitiveBlocks f z := by
      simp only [sensitiveBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← huEq]; exact (Finset.mem_filter.mp hu).2
    have hsub : B \ (S ∩ B) ⊆ disagreeSet (xorSet u S) z := by
      intro i hi
      have hiB : i ∈ B := (Finset.mem_sdiff.mp hi).1
      have hiS : i ∉ S := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mpr ⟨h, hiB⟩)
      have hui : u i ≠ z i := (Finset.mem_filter.mp hiB).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [xorSet, hiS, hui]⟩
    have htrim : trimSum k r B ≤ ∑ i ∈ disagreeSet (xorSet u S) z, r i :=
      le_trans (trimSum_le_sum_sdiff Finset.inter_subset_right
        (le_trans (Finset.card_le_card Finset.inter_subset_left) hSc))
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hr0 i)
    have hinf : (sensitiveBlocks f z).inf' hB
        (fun B' => γ * (∑ i ∈ B', p i) + (1 - γ) * trimSum k r B') ≤
        γ * (∑ i ∈ B, p i) + (1 - γ) * trimSum k r B := Finset.inf'_le _ hBm
    rw [hacc u S]
    dsimp [s]
    have hmul := mul_le_mul_of_nonneg_left htrim h1γ
    linarith
  · unfold fbsPrimalObj; dsimp [c, s]; linarith

/-- Complete `MainTheorem1Spec (1b-ii)` assembly. -/
theorem main_thm_1b_pvg {n k : ℕ} (hn : 0 < n) (f : BitVecN n → Bool) (z : BitVecN n) (γ : ℝ)
    (hB : (sensitiveBlocks f z).Nonempty) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∃ (pStar rStar : Fin n → ℝ) (μStar : Finset (Fin n) → ℝ)
      (αStar : Fin n → ℝ) (βStar : Finset (Fin n) → Fin n → ℝ),
      FBSPrimalFeasible pStar rStar ∧ FBSDualFeasible (sensitiveBlocks f z) k μStar αStar βStar ∧
      fbsPrimalObj (sensitiveBlocks f z) hB k γ pStar rStar =
        fbsDualObj hn (sensitiveBlocks f z) γ μStar αStar βStar ∧
      (∀ (μ : Finset (Fin n) → ℝ) (α : Fin n → ℝ) (β : Finset (Fin n) → Fin n → ℝ),
        FBSDualFeasible (sensitiveBlocks f z) k μ α β →
        fbsPrimalObj (sensitiveBlocks f z) hB k γ pStar rStar ≤
          fbsDualObj hn (sensitiveBlocks f z) γ μ α β) ∧
      (∀ (T : OracleTree n) (Δ : ℝ), T.Valid → T.queryDepth ≤ 1 →
        PVGAchievesGap (instancePromise f z) k γ T Δ →
        Δ ≤ fbsPrimalObj (sensitiveBlocks f z) hB k γ pStar rStar) ∧
      (∃ T : OracleTree n, T.Valid ∧ T.queryDepth ≤ 1 ∧
        PVGAchievesGap (instancePromise f z) k γ T
          (fbsPrimalObj (sensitiveBlocks f z) hB k γ pStar rStar)) := by
  obtain ⟨pStar, rStar, μStar, αStar, βStar, hpr, hd, hEq, hmax⟩ :=
    fbs_strong_duality hn (sensitiveBlocks f z) hB γ hγ0 hγ1
  refine ⟨pStar, rStar, μStar, αStar, βStar, hpr, hd, hEq, ?_, ?_, ?_⟩
  · intro μ α β hdu
    exact fbs_weak_duality hn (sensitiveBlocks f z) hB γ hγ0 hγ1 pStar rStar hpr μ α β hdu
  · intro T Δ hV hdep hgap
    obtain ⟨p', r', hpr', hle⟩ := pvg_1query_le_fbs hn f z hB γ hγ0 hγ1 T hV hdep Δ hgap
    exact le_trans hle (hmax p' r' hpr')
  · exact ⟨pvgVerifierOfPR z pStar rStar, pvg_1query_realize f z hB γ hγ0 hγ1 pStar rStar hpr⟩

end FaultTolerantOversight
