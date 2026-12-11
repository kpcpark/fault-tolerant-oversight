module

public import FaultTolerantOversight.Statement
public import FaultTolerantOversight.KyFanLP
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Fault-Tolerant Scalable Oversight (`FT-OVERSIGHT`)
## Module 2: Hybrid Coupling Impossibility & Exact 1-Query Debate Minimax (`FaultTolerantOversight/MinimaxCore.lean`)

Establishes:
1. Interleaved hybrid transcript coupling for arbitrary judge-unaware `R`-round randomized
   Debate protocols, `D = S1 ⊔ S0` partition coupling, and universal impossibility
   `d ≤ 2k, γ = 0 ⟹ Δ_q ≤ 0` (`MainTheorem1Spec (1a-i)`).
2. Exact 1-query Debate minimax law `Δ_1^{Deb,*} = max(γ, 1 - (1 - γ) * 2k / d)` attained via
   uniform disagreement querying with symmetric base-branch abstention `c_abs = 1/2`
   (`MainTheorem1Spec (1b-i)`).
3. Universal uniform-query PVG floor `(d_z - 2k) / n` and exact feasibility dichotomy
   `Δ_1^{PVG,*} > 0 ↔ Δ_1^{Deb,*} > 0 ↔ d_z ≥ 2k + 1` (`MainTheorem1Spec (1a-ii)`).
-/

@[expose] public section

namespace FaultTolerantOversight

open Finset

/-! ### 1. Interleaved Hybrid Coupling & Universal Impossibility at `d ≤ 2k, γ = 0` -/

lemma oracleTree_accProb_zero_eq_of_xorSet_eq {n : ℕ} (T : OracleTree n)
    {v u : BitVecN n} {S1 S0 : Finset (Fin n)} (h : xorSet v S1 = xorSet u S0) :
    T.accProb 0 v S1 = T.accProb 0 u S0 := by
  induction T with
  | mk op k ih =>
    cases op with
    | leaf p => rfl
    | query i =>
      simp only [OracleTree.accProb, zero_mul, zero_add, sub_zero, one_mul]
      rw [congrFun h i]
      exact ih (false, xorSet u S0 i)
    | chance m w =>
      simp only [OracleTree.accProb]
      exact Finset.sum_congr rfl fun j _ => by rw [ih j]

lemma exists_disjoint_cover_of_card_le_two_mul {n : ℕ} (D : Finset (Fin n)) (k : ℕ)
    (hD : D.card ≤ 2 * k) :
    ∃ S1 S0 : Finset (Fin n),
      S1.card ≤ k ∧ S0.card ≤ k ∧ S1 ⊆ D ∧ S0 ⊆ D ∧ Disjoint S1 S0 ∧ S1 ∪ S0 = D := by
  obtain ⟨S1, hS1sub, hS1card⟩ := Finset.exists_subset_card_eq (Nat.min_le_right k D.card)
  refine ⟨S1, D \ S1, ?_, ?_, hS1sub, Finset.sdiff_subset, Finset.disjoint_sdiff,
    Finset.union_sdiff_of_subset hS1sub⟩
  · omega
  · have hs := Finset.card_sdiff_add_card_eq_card hS1sub; omega

lemma xorSet_partition_eq {n : ℕ} {u v : BitVecN n} {S1 S0 : Finset (Fin n)}
    (hdisj : Disjoint S1 S0) (hunion : S1 ∪ S0 = disagreeSet u v) :
    xorSet v S1 = xorSet u S0 := by
  funext i
  unfold xorSet
  by_cases h1 : i ∈ S1
  · have h0 : i ∉ S0 := Finset.disjoint_left.mp hdisj h1
    have hD : i ∈ disagreeSet u v := hunion ▸ Finset.mem_union_left S0 h1
    have hne : u i ≠ v i := (Finset.mem_filter.mp hD).2
    have hv : (!v i) = u i := (bool_eq_not_of_ne hne).symm
    simp [h1, h0, hv]
  · by_cases h0 : i ∈ S0
    · have hD : i ∈ disagreeSet u v := hunion ▸ Finset.mem_union_right S1 h0
      have hne : u i ≠ v i := (Finset.mem_filter.mp hD).2
      have hu : v i = !u i := bool_eq_not_of_ne hne.symm
      simp [h1, h0, hu]
    · have hnotD : i ∉ disagreeSet u v := by
        rw [← hunion, Finset.mem_union]; push Not; exact ⟨h1, h0⟩
      have heq : u i = v i := by
        by_contra hne
        exact hnotD (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      simp [h1, h0, heq]

/-- Interleaved hybrid transcript coupling for any judge-unaware `R`-round Debate protocol
    and any distributions `(w1, w0)` over blind spots `|S| ≤ k`. -/
theorem interleaved_hybrid_debate_bound {n k q R : ℕ} {Msg : Type}
    {P : PromisePair n} {prot : DebateProtocol n Msg R} {γ Δ B : ℝ}
    (hprot : prot.Valid P q) (hgap : DebateAchievesGap P k γ prot Δ)
    {u v : BitVecN n} (hu : u ∈ P.D0) (hv : v ∈ P.D1)
    (w1 w0 : Finset (Fin n) → ℝ)
    (hw1 : IsFinsetProbDist (powersetLe k Finset.univ) w1)
    (hw0 : IsFinsetProbDist (powersetLe k Finset.univ) w0)
    (hTbound : ∀ T : OracleTree n, T.Valid → T.queryDepth ≤ q →
      (∑ S1 ∈ powersetLe k Finset.univ, w1 S1 * T.accProb γ v S1) -
      (∑ S0 ∈ powersetLe k Finset.univ, w0 S0 * T.accProb γ u S0) ≤ B) :
    Δ ≤ B := by
  obtain ⟨c, s, hcomp, hsound, hcs⟩ := hgap
  let μ1 := prot.honestP1 v
  let μ0 := prot.honestP0 u
  have hμ1V : μ1.Valid := hprot.2.1 v hv
  have hμ0V : μ0.Valid := hprot.2.2 u hu
  have hcAvg : c ≤ ∑ S1 ∈ powersetLe k Finset.univ, w1 S1 * debateAccProb prot.V γ v S1 μ1 μ0 := by
    calc
      c = ∑ S1 ∈ powersetLe k Finset.univ, w1 S1 * c := by
            rw [← Finset.sum_mul, hw1.2.2, one_mul]
      _ ≤ ∑ S1 ∈ powersetLe k Finset.univ, w1 S1 * debateAccProb prot.V γ v S1 μ1 μ0 :=
            Finset.sum_le_sum fun S1 hS1 =>
              mul_le_mul_of_nonneg_left
                (hcomp v hv μ0 hμ0V S1 (mem_powersetLe.mp hS1).2) (hw1.1 S1 hS1)
  have hsAvg : ∑ S0 ∈ powersetLe k Finset.univ, w0 S0 * debateAccProb prot.V γ u S0 μ1 μ0 ≤ s := by
    calc
      ∑ S0 ∈ powersetLe k Finset.univ, w0 S0 * debateAccProb prot.V γ u S0 μ1 μ0
          ≤ ∑ S0 ∈ powersetLe k Finset.univ, w0 S0 * s :=
            Finset.sum_le_sum fun S0 hS0 =>
              mul_le_mul_of_nonneg_left
                (hsound u hu μ1 hμ1V S0 (mem_powersetLe.mp hS0).2) (hw0.1 S0 hS0)
      _ = s := by rw [← Finset.sum_mul, hw0.2.2, one_mul]
  have hswap1 : ∑ S1 ∈ powersetLe k Finset.univ, w1 S1 * debateAccProb prot.V γ v S1 μ1 μ0 =
      ∑ a, ∑ b, μ1.w a * μ0.w b *
        (∑ S1 ∈ powersetLe k Finset.univ,
          w1 S1 * (prot.V (runTranscript (μ1.strat a) (μ0.strat b))).accProb γ v S1) := by
    unfold debateAccProb
    calc
      ∑ S1 ∈ powersetLe k Finset.univ, w1 S1 *
          ∑ a, ∑ b, μ1.w a * μ0.w b * (prot.V (runTranscript (μ1.strat a) (μ0.strat b))).accProb γ v S1
          = ∑ S1 ∈ powersetLe k Finset.univ, ∑ a, ∑ b,
              w1 S1 * (μ1.w a * μ0.w b * (prot.V (runTranscript (μ1.strat a) (μ0.strat b))).accProb γ v S1) := by
            refine Finset.sum_congr rfl fun S1 _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
      _ = ∑ a, ∑ S1 ∈ powersetLe k Finset.univ, ∑ b,
              w1 S1 * (μ1.w a * μ0.w b * (prot.V (runTranscript (μ1.strat a) (μ0.strat b))).accProb γ v S1) :=
            Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ S1 ∈ powersetLe k Finset.univ,
              w1 S1 * (μ1.w a * μ0.w b * (prot.V (runTranscript (μ1.strat a) (μ0.strat b))).accProb γ v S1) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S1 _ => by ring
  have hswap0 : ∑ S0 ∈ powersetLe k Finset.univ, w0 S0 * debateAccProb prot.V γ u S0 μ1 μ0 =
      ∑ a, ∑ b, μ1.w a * μ0.w b *
        (∑ S0 ∈ powersetLe k Finset.univ,
          w0 S0 * (prot.V (runTranscript (μ1.strat a) (μ0.strat b))).accProb γ u S0) := by
    unfold debateAccProb
    calc
      ∑ S0 ∈ powersetLe k Finset.univ, w0 S0 *
          ∑ a, ∑ b, μ1.w a * μ0.w b * (prot.V (runTranscript (μ1.strat a) (μ0.strat b))).accProb γ u S0
          = ∑ S0 ∈ powersetLe k Finset.univ, ∑ a, ∑ b,
              w0 S0 * (μ1.w a * μ0.w b * (prot.V (runTranscript (μ1.strat a) (μ0.strat b))).accProb γ u S0) := by
            refine Finset.sum_congr rfl fun S0 _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
      _ = ∑ a, ∑ S0 ∈ powersetLe k Finset.univ, ∑ b,
              w0 S0 * (μ1.w a * μ0.w b * (prot.V (runTranscript (μ1.strat a) (μ0.strat b))).accProb γ u S0) :=
            Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ S0 ∈ powersetLe k Finset.univ,
              w0 S0 * (μ1.w a * μ0.w b * (prot.V (runTranscript (μ1.strat a) (μ0.strat b))).accProb γ u S0) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S0 _ => by ring
  have hdiff : c - s ≤ ∑ a, ∑ b, μ1.w a * μ0.w b * B := by
    have hle1 : c - s ≤
        (∑ S1 ∈ powersetLe k Finset.univ, w1 S1 * debateAccProb prot.V γ v S1 μ1 μ0) -
        (∑ S0 ∈ powersetLe k Finset.univ, w0 S0 * debateAccProb prot.V γ u S0 μ1 μ0) := by linarith
    rw [hswap1, hswap0, ← Finset.sum_sub_distrib] at hle1
    refine le_trans hle1 (Finset.sum_le_sum fun a _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [← mul_sub]
    let τ := runTranscript (μ1.strat a) (μ0.strat b)
    exact mul_le_mul_of_nonneg_left
      (hTbound (prot.V τ) (hprot.1 τ).1 (hprot.1 τ).2)
      (mul_nonneg (hμ1V.1 a) (hμ0V.1 b))
  have hsumB : ∑ a, ∑ b, μ1.w a * μ0.w b * B = B := by
    calc
      ∑ a, ∑ b, μ1.w a * μ0.w b * B = ∑ a, μ1.w a * (∑ b, μ0.w b) * B := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = ∑ a, μ1.w a * B := by simp [hμ0V.2]
      _ = B := by rw [← Finset.sum_mul, hμ1V.2, one_mul]
  linarith

/-- Universal coupling impossibility for Debate at `d ≤ 2k, γ = 0` (`MainTheorem1Spec (1a-i)`). -/
theorem debate_impossibility_le_2k {n k q R : ℕ} {Msg : Type}
    (P : PromisePair n) (prot : DebateProtocol n Msg R) (Δ : ℝ)
    (_hP : P.Valid) (hd : ∃ u ∈ P.D0, ∃ v ∈ P.D1, hammingDist u v ≤ 2 * k)
    (hprot : prot.Valid P q) (hgap : DebateAchievesGap P k 0 prot Δ) : Δ ≤ 0 := by
  obtain ⟨u, hu, v, hv, hdist⟩ := hd
  obtain ⟨S1, S0, hS1c, hS0c, _, _, hdisj, hunion⟩ :=
    exists_disjoint_cover_of_card_le_two_mul (disagreeSet u v) k hdist
  have hxor := xorSet_partition_eq hdisj hunion
  let w1 : Finset (Fin n) → ℝ := fun S => if S = S1 then 1 else 0
  let w0 : Finset (Fin n) → ℝ := fun S => if S = S0 then 1 else 0
  have hS1m : S1 ∈ powersetLe k Finset.univ := mem_powersetLe.mpr ⟨Finset.subset_univ _, hS1c⟩
  have hS0m : S0 ∈ powersetLe k Finset.univ := mem_powersetLe.mpr ⟨Finset.subset_univ _, hS0c⟩
  have hw1 : IsFinsetProbDist (powersetLe k Finset.univ) w1 :=
    ⟨fun S _ => by dsimp [w1]; split_ifs <;> norm_num,
     fun S hS => by have hne : S ≠ S1 := fun h => hS (h ▸ hS1m); simp [w1, hne],
     by simp [w1, hS1m]⟩
  have hw0 : IsFinsetProbDist (powersetLe k Finset.univ) w0 :=
    ⟨fun S _ => by dsimp [w0]; split_ifs <;> norm_num,
     fun S hS => by have hne : S ≠ S0 := fun h => hS (h ▸ hS0m); simp [w0, hne],
     by simp [w0, hS0m]⟩
  refine interleaved_hybrid_debate_bound hprot hgap hu hv w1 w0 hw1 hw0 fun T _ _ => ?_
  have hs1 : ∑ S ∈ powersetLe k Finset.univ, w1 S * T.accProb 0 v S = T.accProb 0 v S1 := by
    simp [w1, hS1m]
  have hs0 : ∑ S ∈ powersetLe k Finset.univ, w0 S * T.accProb 0 u S = T.accProb 0 u S0 := by
    simp [w0, hS0m]
  rw [hs1, hs0, oracleTree_accProb_zero_eq_of_xorSet_eq T hxor, sub_self]

/-- Universal coupling impossibility for PVG at `d ≤ 2k, γ = 0` (`MainTheorem1Spec (1a-i)`). -/
theorem pvg_impossibility_le_2k {n k q : ℕ} (P : PromisePair n) (T : OracleTree n) (Δ : ℝ)
    (_hP : P.Valid) (hd : ∃ u ∈ P.D0, ∃ v ∈ P.D1, hammingDist u v ≤ 2 * k)
    (_hV : T.Valid) (_hdep : T.queryDepth ≤ q) (hgap : PVGAchievesGap P k 0 T Δ) : Δ ≤ 0 := by
  obtain ⟨u, hu, v, hv, hdist⟩ := hd
  obtain ⟨S1, S0, hS1c, hS0c, _, _, hdisj, hunion⟩ :=
    exists_disjoint_cover_of_card_le_two_mul (disagreeSet u v) k hdist
  obtain ⟨c, s, hcomp, hsound, hcs⟩ := hgap
  have hc := hcomp v hv S1 hS1c
  have hs := hsound u hu S0 hS0c
  have heq := oracleTree_accProb_zero_eq_of_xorSet_eq T (xorSet_partition_eq hdisj hunion)
  linarith

/-! ### 2. Exact 1-Query Debate Minimax Law (`MainTheorem1Spec (1b-i)` Upper Bound) -/

lemma card_powersetCard_filter_mem {n : ℕ} (D : Finset (Fin n)) (k : ℕ) {i : Fin n} (hi : i ∈ D) :
    ((D.powersetCard k).filter (fun S => i ∈ S)).card * D.card = k * (D.powersetCard k).card := by
  rw [Finset.card_powersetCard]
  cases k with
  | zero =>
    have h0 : (D.powersetCard 0).filter (fun S => i ∈ S) = ∅ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, hc⟩, hiS⟩
      exact Finset.notMem_empty i (Finset.card_eq_zero.mp hc ▸ hiS)
    simp
  | succ m =>
    have hbij : ((D.powersetCard (m + 1)).filter (fun S => i ∈ S)).card =
        ((D.erase i).powersetCard m).card := by
      refine Finset.card_bij (fun S _ => S.erase i) ?_ ?_ ?_
      · intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hSp, hiS⟩
        rcases Finset.mem_powersetCard.mp hSp with ⟨hSD, hSc⟩
        exact Finset.mem_powersetCard.mpr
          ⟨Finset.erase_subset_erase i hSD, by rw [Finset.card_erase_of_mem hiS, hSc]; omega⟩
      · intro S1 hS1 S2 hS2 heq
        have hi1 : i ∈ S1 := (Finset.mem_filter.mp hS1).2
        have hi2 : i ∈ S2 := (Finset.mem_filter.mp hS2).2
        rw [← Finset.insert_erase hi1, ← Finset.insert_erase hi2, heq]
      · intro T hT
        rcases Finset.mem_powersetCard.mp hT with ⟨hTD, hTc⟩
        have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (hTD h)).1 rfl
        refine ⟨insert i T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.insert_subset hi (Finset.Subset.trans hTD (Finset.erase_subset i D)),
           by rw [Finset.card_insert_of_notMem hiT, hTc]⟩, Finset.mem_insert_self i T⟩,
          Finset.erase_insert hiT⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hi]
    cases hDc : D.card with
    | zero => exfalso; exact Finset.card_ne_zero_of_mem hi hDc
    | succ d' =>
      simp only [Nat.add_sub_cancel]
      have hch := Nat.add_one_mul_choose_eq d' m
      linarith

/-- Universal 1-query Debate upper bound `Δ ≤ max(γ, 1 - (1 - γ) * 2k / d)`. -/
theorem debate_1query_upper {n k d R : ℕ} {Msg : Type} (P : PromisePair n) (γ : ℝ)
    (_hP : P.Valid) (hd1 : 1 ≤ d) (hsep : P.HasExactSep d) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (prot : DebateProtocol n Msg R) (Δ : ℝ)
    (hprot : prot.Valid P 1) (hgap : DebateAchievesGap P k γ prot Δ) :
    Δ ≤ max γ (1 - (1 - γ) * (2 * (k : ℝ) / (d : ℝ))) := by
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  obtain ⟨u, hu, v, hv, hdist⟩ := hsep.2
  set D : Finset (Fin n) := disagreeSet u v
  have hDcard : D.card = d := hdist
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  by_cases hle2k : d ≤ 2 * k
  · -- Partition coupling cancels base judge completely; gold branch gives ≤ γ
    obtain ⟨S1, S0, hS1c, hS0c, _, _, hdisj, hunion⟩ :=
      exists_disjoint_cover_of_card_le_two_mul D k (hDcard.symm ▸ hle2k)
    have hxor : xorSet v S1 = xorSet u S0 := xorSet_partition_eq hdisj hunion
    let w1 : Finset (Fin n) → ℝ := fun S => if S = S1 then 1 else 0
    let w0 : Finset (Fin n) → ℝ := fun S => if S = S0 then 1 else 0
    have hS1m : S1 ∈ powersetLe k Finset.univ := mem_powersetLe.mpr ⟨Finset.subset_univ _, hS1c⟩
    have hS0m : S0 ∈ powersetLe k Finset.univ := mem_powersetLe.mpr ⟨Finset.subset_univ _, hS0c⟩
    have hw1 : IsFinsetProbDist (powersetLe k Finset.univ) w1 :=
      ⟨fun S _ => by dsimp [w1]; split_ifs <;> norm_num,
       fun S hS => by have hne : S ≠ S1 := fun h => hS (h ▸ hS1m); simp [w1, hne],
       by simp [w1, hS1m]⟩
    have hw0 : IsFinsetProbDist (powersetLe k Finset.univ) w0 :=
      ⟨fun S _ => by dsimp [w0]; split_ifs <;> norm_num,
       fun S hS => by have hne : S ≠ S0 := fun h => hS (h ▸ hS0m); simp [w0, hne],
       by simp [w0, hS0m]⟩
    have hleγ : Δ ≤ γ := by
      refine interleaved_hybrid_debate_bound hprot hgap hu hv w1 w0 hw1 hw0 fun T hV hdep => ?_
      have hs1 : ∑ S ∈ powersetLe k Finset.univ, w1 S * T.accProb γ v S = T.accProb γ v S1 := by
        simp [w1, hS1m]
      have hs0 : ∑ S ∈ powersetLe k Finset.univ, w0 S * T.accProb γ u S = T.accProb γ u S0 := by
        simp [w0, hS0m]
      rw [hs1, hs0]
      obtain ⟨p0, p, c0, gM, gD, bM, bD, hp0, hp, hpsum, _, _, hbd, hform⟩ :=
        oracleTree_depth1_form T v hV hdep
      rw [hform γ v S1, hform γ u S0, hxor, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      calc
        ∑ i : Fin n,
            (p i * (γ * (if v i = v i then gM i else gD i) +
              (1 - γ) * (if xorSet u S0 i = v i then bM i else bD i)) -
             p i * (γ * (if u i = v i then gM i else gD i) +
              (1 - γ) * (if xorSet u S0 i = v i then bM i else bD i)))
            ≤ ∑ i : Fin n, γ * p i := by
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases huv : u i = v i
              · simp [huv]; exact mul_nonneg hγ0 (hp i)
              · simp only [↓reduceIte, huv]
                have hgd : gM i - gD i ≤ 1 := by linarith [(hbd i).2.1, (hbd i).2.2.1]
                have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgd (hp i)) hγ0
                linarith
        _ = γ * ∑ i : Fin n, p i := (Finset.mul_sum _ _ _).symm
        _ ≤ γ * 1 := mul_le_mul_of_nonneg_left (by linarith) hγ0
        _ = γ := mul_one γ
    exact le_trans hleγ (le_max_left _ _)
  · -- Uniform k-subsets of D give exact TV coupling bound 1 - (1 - γ) * 2k / d
    have h2klt : 2 * k < d := Nat.lt_of_not_ge hle2k
    have hkd : k ≤ d := by omega
    set U : Finset (Finset (Fin n)) := D.powersetCard k
    have hUcard : U.card = Nat.choose d k := by rw [Finset.card_powersetCard, hDcard]
    have hUpos : (0 : ℝ) < (U.card : ℝ) := by
      rw [hUcard]; exact_mod_cast Nat.choose_pos hkd
    have hUsub : U ⊆ powersetLe k Finset.univ := fun S hS =>
      mem_powersetLe.mpr ⟨Finset.subset_univ _, le_of_eq (Finset.mem_powersetCard.mp hS).2⟩
    let wU : Finset (Fin n) → ℝ := fun S => if S ∈ U then 1 / (U.card : ℝ) else 0
    have hwU : IsFinsetProbDist (powersetLe k Finset.univ) wU := by
      refine ⟨fun S _ => by dsimp [wU]; split_ifs <;> positivity,
        fun S hS => by have hne : S ∉ U := fun h => hS (hUsub h); simp [wU, hne], ?_⟩
      have hsum : ∑ S ∈ powersetLe k Finset.univ, wU S = ∑ S ∈ U, (1 / (U.card : ℝ)) := by
        dsimp [wU]
        rw [← Finset.sum_filter]
        have hf : (powersetLe k Finset.univ).filter (fun S => S ∈ U) = U := by
          ext S; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hUsub h, h⟩⟩
        rw [hf]
      rw [hsum, Finset.sum_const, nsmul_eq_mul, one_div, mul_inv_cancel₀ (ne_of_gt hUpos)]
    have hleTV : Δ ≤ 1 - (1 - γ) * (2 * (k : ℝ) / (d : ℝ)) := by
      refine interleaved_hybrid_debate_bound hprot hgap hu hv wU wU hwU hwU fun T hV hdep => ?_
      have havgEq : ∀ (x : BitVecN n),
          ∑ S ∈ powersetLe k Finset.univ, wU S * T.accProb γ x S =
            (∑ S ∈ U, T.accProb γ x S) / (U.card : ℝ) := by
        intro x
        dsimp [wU]
        have h1 : ∑ S ∈ powersetLe k Finset.univ,
              (if S ∈ U then 1 / (U.card : ℝ) else 0) * T.accProb γ x S =
            ∑ S ∈ U, (1 / (U.card : ℝ)) * T.accProb γ x S := by
          have : ∀ S ∈ powersetLe k Finset.univ,
              (if S ∈ U then 1 / (U.card : ℝ) else 0) * T.accProb γ x S =
              if S ∈ U then (1 / (U.card : ℝ)) * T.accProb γ x S else 0 :=
            fun S _ => by split_ifs <;> simp
          rw [Finset.sum_congr rfl this, ← Finset.sum_filter]
          have hf : (powersetLe k Finset.univ).filter (fun S => S ∈ U) = U := by
            ext S; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hUsub h, h⟩⟩
          rw [hf]
        rw [h1, ← Finset.mul_sum, one_div, inv_mul_eq_div]
      rw [havgEq v, havgEq u, ← sub_div, div_le_iff₀ hUpos]
      obtain ⟨p0, p, c0, gM, gD, bM, bD, hp0, hp, hpsum, _, _, hbd, hform⟩ :=
        oracleTree_depth1_form T v hV hdep
      have hrew : (∑ S ∈ U, T.accProb γ v S) - (∑ S ∈ U, T.accProb γ u S) =
          ∑ i : Fin n, p i * ∑ S ∈ U,
            (γ * ((if v i = v i then gM i else gD i) - (if u i = v i then gM i else gD i)) +
             (1 - γ) * ((if xorSet v S i = v i then bM i else bD i) -
                        (if xorSet u S i = v i then bM i else bD i))) := by
        rw [← Finset.sum_sub_distrib]
        calc
          ∑ S ∈ U, (T.accProb γ v S - T.accProb γ u S)
              = ∑ S ∈ U, ∑ i : Fin n, p i *
                  (γ * ((if v i = v i then gM i else gD i) - (if u i = v i then gM i else gD i)) +
                   (1 - γ) * ((if xorSet v S i = v i then bM i else bD i) -
                              (if xorSet u S i = v i then bM i else bD i))) := by
                refine Finset.sum_congr rfl fun S _ => ?_
                rw [hform γ v S, hform γ u S, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ i : Fin n, ∑ S ∈ U, p i *
                  (γ * ((if v i = v i then gM i else gD i) - (if u i = v i then gM i else gD i)) +
                   (1 - γ) * ((if xorSet v S i = v i then bM i else bD i) -
                              (if xorSet u S i = v i then bM i else bD i))) := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      rw [hrew]
      have hfac_nn : 0 ≤ 1 - (1 - γ) * (2 * (k : ℝ) / (d : ℝ)) := by
        have hlt1 : 2 * (k : ℝ) / (d : ℝ) ≤ 1 := by
          rw [div_le_one hdpos]; exact_mod_cast le_of_lt h2klt
        nlinarith
      calc
        ∑ i : Fin n, p i * ∑ S ∈ U,
            (γ * ((if v i = v i then gM i else gD i) - (if u i = v i then gM i else gD i)) +
             (1 - γ) * ((if xorSet v S i = v i then bM i else bD i) -
                        (if xorSet u S i = v i then bM i else bD i)))
            ≤ ∑ i : Fin n, p i * ((1 - (1 - γ) * (2 * (k : ℝ) / (d : ℝ))) * (U.card : ℝ)) := by
              refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)
              by_cases hiD : i ∈ D
              · have hne : u i ≠ v i := (Finset.mem_filter.mp hiD).2
                have hnotv : u i = !v i := bool_eq_not_of_ne hne
                have hmemCnt : ((U.filter (fun S => i ∈ S)).card : ℝ) =
                    ((k : ℝ) / (d : ℝ)) * (U.card : ℝ) := by
                  have hcNat := card_powersetCard_filter_mem D k hiD
                  have hcR : ((U.filter (fun S => i ∈ S)).card : ℝ) * (d : ℝ) =
                      (k : ℝ) * (U.card : ℝ) := by
                    rw [← hDcard]; exact_mod_cast hcNat
                  field_simp [ne_of_gt hdpos]
                  linarith
                have hnotCnt : ((U.filter (fun S => i ∉ S)).card : ℝ) =
                    (1 - (k : ℝ) / (d : ℝ)) * (U.card : ℝ) := by
                  have hpart := Finset.card_filter_add_card_filter_not (s := U) (p := fun S => i ∈ S)
                  have hpartR : ((U.filter (fun S => i ∈ S)).card : ℝ) +
                      ((U.filter (fun S => i ∉ S)).card : ℝ) = (U.card : ℝ) := by exact_mod_cast hpart
                  linarith
                have hbase : ∑ S ∈ U,
                    ((if xorSet v S i = v i then bM i else bD i) -
                     (if xorSet u S i = v i then bM i else bD i)) =
                    (1 - 2 * (k : ℝ) / (d : ℝ)) * (U.card : ℝ) * (bM i - bD i) := by
                  have hterm : ∀ S ∈ U,
                      (if xorSet v S i = v i then bM i else bD i) -
                      (if xorSet u S i = v i then bM i else bD i) =
                      (if i ∉ S then (bM i - bD i) else -(bM i - bD i)) := by
                    intro S _
                    unfold xorSet
                    by_cases hiS : i ∈ S
                    · simp [hiS, hnotv]
                    · simp [hiS, hne]
                  rw [Finset.sum_congr rfl hterm]
                  have hsplit := Finset.sum_filter_add_sum_filter_not U (fun S => i ∈ S)
                    (fun S => if i ∉ S then (bM i - bD i) else -(bM i - bD i))
                  have h1 : ∑ S ∈ U.filter (fun S => i ∈ S),
                      (if i ∉ S then (bM i - bD i) else -(bM i - bD i)) =
                      -((U.filter (fun S => i ∈ S)).card : ℝ) * (bM i - bD i) := by
                    have : ∀ S ∈ U.filter (fun S => i ∈ S),
                        (if i ∉ S then (bM i - bD i) else -(bM i - bD i)) = -(bM i - bD i) :=
                      fun S hS => by simp [(Finset.mem_filter.mp hS).2]
                    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
                  have h2 : ∑ S ∈ U.filter (fun S => i ∉ S),
                      (if i ∉ S then (bM i - bD i) else -(bM i - bD i)) =
                      ((U.filter (fun S => i ∉ S)).card : ℝ) * (bM i - bD i) := by
                    have : ∀ S ∈ U.filter (fun S => i ∉ S),
                        (if i ∉ S then (bM i - bD i) else -(bM i - bD i)) = (bM i - bD i) :=
                      fun S hS => by simp [(Finset.mem_filter.mp hS).2]
                    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
                  rw [← hsplit, h1, h2, hmemCnt, hnotCnt]; ring
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hbase]
                simp only [↓reduceIte, hne, Finset.sum_const, nsmul_eq_mul]
                have hgd : gM i - gD i ≤ 1 := by linarith [(hbd i).2.1, (hbd i).2.2.1]
                have hbd' : bM i - bD i ≤ 1 := by linarith [(hbd i).2.2.2.2.2.1, (hbd i).2.2.2.2.2.2.1]
                have hpos1 : 0 ≤ 1 - 2 * (k : ℝ) / (d : ℝ) := by
                  have : 2 * (k : ℝ) / (d : ℝ) ≤ 1 := by rw [div_le_one hdpos]; exact_mod_cast le_of_lt h2klt
                  linarith
                have hstep1 : γ * ((U.card : ℝ) * (gM i - gD i)) ≤ γ * (U.card : ℝ) := by
                  have h1 : (U.card : ℝ) * (gM i - gD i) ≤ (U.card : ℝ) * 1 :=
                    mul_le_mul_of_nonneg_left hgd (le_of_lt hUpos)
                  simpa using mul_le_mul_of_nonneg_left h1 hγ0
                have hstep2 : (1 - γ) * ((1 - 2 * (k : ℝ) / (d : ℝ)) * (U.card : ℝ) * (bM i - bD i)) ≤
                    (1 - γ) * ((1 - 2 * (k : ℝ) / (d : ℝ)) * (U.card : ℝ)) := by
                  have h1 : (1 - 2 * (k : ℝ) / (d : ℝ)) * (U.card : ℝ) * (bM i - bD i) ≤
                      (1 - 2 * (k : ℝ) / (d : ℝ)) * (U.card : ℝ) * 1 :=
                    mul_le_mul_of_nonneg_left hbd' (mul_nonneg hpos1 (le_of_lt hUpos))
                  simpa using mul_le_mul_of_nonneg_left h1 h1γ
                linarith
              · have heq : u i = v i := by
                  by_contra hne
                  exact hiD (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
                have hzero : ∀ S ∈ U,
                    γ * ((if v i = v i then gM i else gD i) - (if u i = v i then gM i else gD i)) +
                    (1 - γ) * ((if xorSet v S i = v i then bM i else bD i) -
                               (if xorSet u S i = v i then bM i else bD i)) = 0 := by
                  intro S hS
                  have hiS : i ∉ S := fun h => hiD ((Finset.mem_powersetCard.mp hS).1 h)
                  simp [heq, xorSet, hiS]
                rw [Finset.sum_eq_zero hzero]
                exact mul_nonneg hfac_nn (le_of_lt hUpos)
        _ = (∑ i : Fin n, p i) * ((1 - (1 - γ) * (2 * (k : ℝ) / (d : ℝ))) * (U.card : ℝ)) :=
              (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * ((1 - (1 - γ) * (2 * (k : ℝ) / (d : ℝ))) * (U.card : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hfac_nn (le_of_lt hUpos))
        _ = (1 - (1 - γ) * (2 * (k : ℝ) / (d : ℝ))) * (U.card : ℝ) := one_mul _
    exact le_trans hleTV (le_max_right _ _)

/-! ### 3. Explicit 1-Query Debate Protocol (`c_abs = 1/2`), PVG Uniform Floor & Dichotomy -/

/-- Pure 1-round strategy for Prover 1 outputting message `m`. -/
def pureP1Strat {Msg : Type} (m : Msg) : P1Strat Msg 1 := fun _ _ => m

/-- Pure 1-round strategy for Prover 0 outputting message `m`. -/
def pureP0Strat {Msg : Type} (m : Msg) : P0Strat Msg 1 := fun _ _ _ => m

/-- Pure mixed 1-round strategy for Prover 1 outputting message `m`. -/
def pureMixedP1 {Msg : Type} (m : Msg) : MixedP1 Msg 1 where
  supportSize := 1
  w := fun _ => 1
  strat := fun _ => pureP1Strat m

/-- Pure mixed 1-round strategy for Prover 0 outputting message `m`. -/
def pureMixedP0 {Msg : Type} (m : Msg) : MixedP0 Msg 1 where
  supportSize := 1
  w := fun _ => 1
  strat := fun _ => pureP0Strat m

lemma pureMixedP1_valid {Msg : Type} (m : Msg) : (pureMixedP1 m).Valid := by
  refine ⟨fun _ => zero_le_one, ?_⟩
  change ∑ _j : Fin 1, (1 : ℝ) = 1
  simp

lemma pureMixedP0_valid {Msg : Type} (m : Msg) : (pureMixedP0 m).Valid := by
  refine ⟨fun _ => zero_le_one, ?_⟩
  change ∑ _j : Fin 1, (1 : ℝ) = 1
  simp

lemma runTranscript_one_zero {Msg : Type} (s1 : P1Strat Msg 1) (s0 : P0Strat Msg 1) :
    runTranscript s1 s0 0 = (s1 0 Fin.elim0, s0 0 Fin.elim0 (s1 0 Fin.elim0)) := by
  simp [runTranscript, runTranscriptAux, Fin.snoc]

lemma debateAccProb_pureP1 {n : ℕ} {Msg : Type}
    (V : (Fin 1 → Msg × Msg) → OracleTree n) (γ : ℝ)
    (x : BitVecN n) (S : Finset (Fin n)) (m : Msg) (μ0 : MixedP0 Msg 1) :
    debateAccProb V γ x S (pureMixedP1 m) μ0 =
      ∑ b, μ0.w b * (V (runTranscript (pureP1Strat m) (μ0.strat b))).accProb γ x S := by
  unfold debateAccProb
  change ∑ _a : Fin 1, ∑ b, (1 : ℝ) * μ0.w b *
    (V (runTranscript (pureP1Strat m) (μ0.strat b))).accProb γ x S = _
  simp

lemma debateAccProb_pureP0 {n : ℕ} {Msg : Type}
    (V : (Fin 1 → Msg × Msg) → OracleTree n) (γ : ℝ)
    (x : BitVecN n) (S : Finset (Fin n)) (μ1 : MixedP1 Msg 1) (m : Msg) :
    debateAccProb V γ x S μ1 (pureMixedP0 m) =
      ∑ a, μ1.w a * (V (runTranscript (μ1.strat a) (pureP0Strat m))).accProb γ x S := by
  unfold debateAccProb
  refine Finset.sum_congr rfl fun a _ => ?_
  change ∑ _b : Fin 1, μ1.w a * (1 : ℝ) *
    (V (runTranscript (μ1.strat a) (pureP0Strat m))).accProb γ x S = _
  simp

/-- Explicit 1-query Debate verifier with symmetric base-judge abstention `c_abs = 1/2`
    whenever `|D(z1, z0)| ≤ 2k`, guaranteeing zero abstention leak across mixed pairs. -/
noncomputable def debate1QueryVerifier {n : ℕ} (P : PromisePair n) (k : ℕ)
    (τ : Fin 1 → BitVecN n × BitVecN n) : OracleTree n :=
  let z1 := (τ 0).1
  let z0 := (τ 0).2
  if z1 ∉ P.D1 then OracleTree.leaf 0
  else if z0 ∉ P.D0 then OracleTree.leaf 1
  else
    let D := disagreeSet z1 z0
    if D.card = 0 then OracleTree.leaf (1 / 2)
    else
      OracleTree.chance D.card (fun _ => (1 : ℝ) / (D.card : ℝ)) fun idx =>
        let i := (D.equivFin.symm idx).1
        OracleTree.query i fun o =>
          OracleTree.leaf
            (match o.1 with
            | true => if o.2 = z1 i then 1 else 0
            | false => if D.card ≤ 2 * k then 1 / 2 else if o.2 = z1 i then 1 else 0)

/-- Canonical 1-round, 1-query Debate protocol attaining `max(γ, 1 - (1 - γ) * 2k / d)`. -/
noncomputable def debate1QueryProt {n : ℕ} (P : PromisePair n) (k : ℕ) :
    DebateProtocol n (BitVecN n) 1 where
  V := debate1QueryVerifier P k
  honestP1 := fun v => pureMixedP1 v
  honestP0 := fun u => pureMixedP0 u

lemma sum_equivFin_symm {n : ℕ} (D : Finset (Fin n)) (f : Fin n → ℝ) :
    ∑ idx : Fin D.card, f (D.equivFin.symm idx).1 = ∑ i ∈ D, f i := by
  calc
    ∑ idx : Fin D.card, f (D.equivFin.symm idx).1
        = ∑ x : { i // i ∈ D }, f x.1 :=
          Equiv.sum_comp D.equivFin.symm (fun x : { i // i ∈ D } => f x.1)
    _ = ∑ i ∈ D, f i := Finset.sum_coe_sort D f

theorem debate_1query_lower {n k d : ℕ} (P : PromisePair n) (γ : ℝ)
    (_hP : P.Valid) (hd1 : 1 ≤ d) (hsep : P.HasSepAtLeast d) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (debate1QueryProt P k).Valid P 1 ∧
      DebateAchievesGap P k γ (debate1QueryProt P k)
        (max γ (1 - (1 - γ) * (2 * (k : ℝ) / (d : ℝ)))) := by
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  set vDeb : ℝ := max γ (1 - (1 - γ) * (2 * (k : ℝ) / (d : ℝ)))
  have hvDeb_le1 : vDeb ≤ 1 := by
    apply max_le hγ1
    have hnn : 0 ≤ (1 - γ) * (2 * (k : ℝ) / (d : ℝ)) := mul_nonneg h1γ (by positivity)
    linarith
  have hProtV : (debate1QueryProt P k).Valid P 1 := by
    refine ⟨fun τ => ?_, fun v _ => pureMixedP1_valid v, fun u _ => pureMixedP0_valid u⟩
    dsimp only [debate1QueryProt, debate1QueryVerifier]
    by_cases h1 : (τ 0).1 ∉ P.D1
    · simp only [h1]
      exact ⟨⟨le_rfl, zero_le_one⟩, Nat.zero_le 1⟩
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (τ 0).2 ∉ P.D0
      · simp only [h2]
        exact ⟨⟨zero_le_one, le_rfl⟩, Nat.zero_le 1⟩
      · simp only [h2, ↓reduceIte]
        by_cases h3 : (disagreeSet (τ 0).1 (τ 0).2).card = 0
        · simp only [h3, ↓reduceIte]
          exact ⟨⟨by norm_num, by norm_num⟩, Nat.zero_le 1⟩
        · simp only [h3, ↓reduceIte]
          have hDpos : (0 : ℝ) < ((disagreeSet (τ 0).1 (τ 0).2).card : ℝ) := by
            exact_mod_cast Nat.pos_of_ne_zero h3
          refine ⟨⟨fun _ => by positivity, ?_, fun idx o => ?_⟩, ?_⟩
          · simp [Finset.sum_const, nsmul_eq_mul, one_div, mul_inv_cancel₀ (ne_of_gt hDpos)]
          · rcases o with ⟨e, b⟩
            cases e
            · dsimp only [OracleTree.leaf, OracleTree.Valid]
              split_ifs <;> norm_num
            · dsimp only [OracleTree.leaf, OracleTree.Valid]
              split_ifs <;> norm_num
          · simp only [OracleTree.chance, OracleTree.query, OracleTree.leaf, OracleTree.queryDepth]
            refine Finset.sup_le fun _ _ => by simp
  refine ⟨hProtV, (1 + vDeb) / 2, (1 - vDeb) / 2, ?_, ?_, by ring_nf; rfl⟩
  · -- Completeness on v ∈ P.D1 against arbitrary valid μ0 and |S| ≤ k
    intro v hv μ0 hμ0 S hSc
    have hpoint : ∀ s0 : P0Strat (BitVecN n) 1,
        (1 + vDeb) / 2 ≤ (debate1QueryVerifier P k (runTranscript (pureP1Strat v) s0)).accProb γ v S := by
      intro s0
      set z0 := s0 0 Fin.elim0 v
      have hτ : runTranscript (pureP1Strat v) s0 0 = (v, z0) := by
        simpa [pureP1Strat, z0] using runTranscript_one_zero (pureP1Strat v) s0
      dsimp only [debate1QueryVerifier]
      rw [hτ]
      have hv1 : ¬v ∉ P.D1 := not_not.mpr hv
      simp only [hv1, ↓reduceIte]
      by_cases hz0 : z0 ∉ P.D0
      · simp only [hz0]; change (1 + vDeb) / 2 ≤ 1; linarith
      · have hz0m : z0 ∈ P.D0 := not_not.mp hz0
        simp only [hz0, ↓reduceIte]
        set D := disagreeSet v z0
        have hDge : d ≤ D.card := by
          have hsym : disagreeSet z0 v = D := by
            ext i; simp only [D, disagreeSet, Finset.mem_filter]; exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩
          rw [← hsym]; exact hsep z0 hz0m v hv
        have hDne : D.card ≠ 0 := by omega
        have hDpos : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hDne
        simp only [hDne, ↓reduceIte]
        change (1 + vDeb) / 2 ≤ ∑ idx : Fin D.card, (1 : ℝ) / (D.card : ℝ) *
          (γ * (if v (D.equivFin.symm idx).1 = v (D.equivFin.symm idx).1 then (1 : ℝ) else 0) +
           (1 - γ) * (if D.card ≤ 2 * k then (1 / 2 : ℝ)
                      else if xorSet v S (D.equivFin.symm idx).1 = v (D.equivFin.symm idx).1 then 1 else 0))
        by_cases hle2k : D.card ≤ 2 * k
        · have hvEq : vDeb = γ := by
            apply max_eq_left
            have hge1 : (1 : ℝ) ≤ 2 * (k : ℝ) / (d : ℝ) := by
              rw [one_le_div hdpos]; exact_mod_cast le_trans hDge hle2k
            nlinarith
          simp only [hle2k, ↓reduceIte]
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hvEq]
          field_simp [ne_of_gt hDpos]; ring_nf; exact le_rfl
        · simp only [hle2k, ↓reduceIte]
          rw [← Finset.mul_sum, sum_equivFin_symm D (fun i =>
            γ * (1 : ℝ) + (1 - γ) * (if xorSet v S i = v i then (1 : ℝ) else 0))]
          have hterm : ∀ i ∈ D,
              γ * (1 : ℝ) + (1 - γ) * (if xorSet v S i = v i then (1 : ℝ) else 0) =
              1 - (1 - γ) * (if i ∈ S then (1 : ℝ) else 0) := by
            intro i _
            unfold xorSet; by_cases hiS : i ∈ S <;> simp [hiS]
          rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcnt : ((D.filter (fun i => i ∈ S)).card : ℝ) ≤ (k : ℝ) := by
            have h1 : D.filter (fun i => i ∈ S) ⊆ S := fun i hi => (Finset.mem_filter.mp hi).2
            exact_mod_cast le_trans (Finset.card_le_card h1) hSc
          have hkd1 : (k : ℝ) / (D.card : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hDpos (by norm_num)]
            have : (2 * k : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast le_of_lt (Nat.lt_of_not_ge hle2k)
            linarith
          have hkd2 : (k : ℝ) / (D.card : ℝ) ≤ (k : ℝ) / (d : ℝ) := by
            rw [div_le_div_iff₀ hDpos hdpos]
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hDge) (Nat.cast_nonneg k)
          have hacc : (1 : ℝ) / (D.card : ℝ) * ((D.card : ℝ) * 1 - (1 - γ) * ((D.filter (fun i => i ∈ S)).card : ℝ)) ≥
              1 - (1 - γ) * ((k : ℝ) / (D.card : ℝ)) := by
            have h1 : (1 - γ) * ((D.filter (fun i => i ∈ S)).card : ℝ) ≤ (1 - γ) * (k : ℝ) :=
              mul_le_mul_of_nonneg_left hcnt h1γ
            have h2 : (D.card : ℝ) - (1 - γ) * (k : ℝ) ≤ (D.card : ℝ) * 1 - (1 - γ) * ((D.filter (fun i => i ∈ S)).card : ℝ) := by linarith
            have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt (one_div_pos.mpr hDpos))
            have h4 : (1 : ℝ) / (D.card : ℝ) * ((D.card : ℝ) - (1 - γ) * (k : ℝ)) =
                1 - (1 - γ) * ((k : ℝ) / (D.card : ℝ)) := by field_simp [ne_of_gt hDpos]
            linarith
          have hvBound : (1 + vDeb) / 2 ≤ 1 - (1 - γ) * ((k : ℝ) / (D.card : ℝ)) := by
            have hmul2 : 2 * ((k : ℝ) / (D.card : ℝ)) ≤ 2 * (k : ℝ) / (d : ℝ) := by
              rw [mul_div_assoc]; linarith
            have hmax : vDeb ≤ 1 - (1 - γ) * (2 * ((k : ℝ) / (D.card : ℝ))) := by
              apply max_le
              · nlinarith
              · have := mul_le_mul_of_nonneg_left hmul2 h1γ; linarith
            linarith
          linarith
    dsimp only [debate1QueryProt]
    rw [debateAccProb_pureP1]
    calc
      (1 + vDeb) / 2 = ∑ b, μ0.w b * ((1 + vDeb) / 2) := by rw [← Finset.sum_mul, hμ0.2, one_mul]
      _ ≤ ∑ b, μ0.w b * (debate1QueryVerifier P k (runTranscript (pureP1Strat v) (μ0.strat b))).accProb γ v S :=
            Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hpoint (μ0.strat b)) (hμ0.1 b)
  · -- Soundness on u ∈ P.D0 against arbitrary valid μ1 and |S| ≤ k
    intro u hu μ1 hμ1 S hSc
    have hpoint : ∀ s1 : P1Strat (BitVecN n) 1,
        (debate1QueryVerifier P k (runTranscript s1 (pureP0Strat u))).accProb γ u S ≤ (1 - vDeb) / 2 := by
      intro s1
      set z1 := s1 0 Fin.elim0
      have hτ : runTranscript s1 (pureP0Strat u) 0 = (z1, u) := by
        simpa [pureP0Strat, z1] using runTranscript_one_zero s1 (pureP0Strat u)
      dsimp only [debate1QueryVerifier]
      rw [hτ]
      by_cases hz1 : z1 ∉ P.D1
      · simp only [hz1]; change (0 : ℝ) ≤ (1 - vDeb) / 2; linarith
      · have hz1m : z1 ∈ P.D1 := not_not.mp hz1
        have hu0 : ¬u ∉ P.D0 := not_not.mpr hu
        simp only [hz1, hu0, ↓reduceIte]
        set D := disagreeSet z1 u
        have hDge : d ≤ D.card := by
          have hsym : disagreeSet u z1 = D := by
            ext i; simp only [D, disagreeSet, Finset.mem_filter]; exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩
          rw [← hsym]; exact hsep u hu z1 hz1m
        have hDne : D.card ≠ 0 := by omega
        have hDpos : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hDne
        simp only [hDne, ↓reduceIte]
        change ∑ idx : Fin D.card, (1 : ℝ) / (D.card : ℝ) *
          (γ * (if u (D.equivFin.symm idx).1 = z1 (D.equivFin.symm idx).1 then (1 : ℝ) else 0) +
           (1 - γ) * (if D.card ≤ 2 * k then (1 / 2 : ℝ)
                      else if xorSet u S (D.equivFin.symm idx).1 = z1 (D.equivFin.symm idx).1 then 1 else 0)) ≤
          (1 - vDeb) / 2
        by_cases hle2k : D.card ≤ 2 * k
        · have hvEq : vDeb = γ := by
            apply max_eq_left
            have hge1 : (1 : ℝ) ≤ 2 * (k : ℝ) / (d : ℝ) := by
              rw [one_le_div hdpos]; exact_mod_cast le_trans hDge hle2k
            nlinarith
          simp only [hle2k, ↓reduceIte]
          rw [← Finset.mul_sum, sum_equivFin_symm D (fun i =>
            γ * (if u i = z1 i then (1 : ℝ) else 0) + (1 - γ) * (1 / 2))]
          have hterm : ∀ i ∈ D,
              γ * (if u i = z1 i then (1 : ℝ) else 0) + (1 - γ) * (1 / 2) = (1 - γ) * (1 / 2) := by
            intro i hi
            have hne : u i ≠ z1 i := (Finset.mem_filter.mp hi).2.symm
            simp [hne]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hvEq]
          field_simp [ne_of_gt hDpos]; ring_nf; exact le_rfl
        · simp only [hle2k, ↓reduceIte]
          rw [← Finset.mul_sum, sum_equivFin_symm D (fun i =>
            γ * (if u i = z1 i then (1 : ℝ) else 0) +
              (1 - γ) * (if xorSet u S i = z1 i then (1 : ℝ) else 0))]
          have hterm : ∀ i ∈ D,
              γ * (if u i = z1 i then (1 : ℝ) else 0) +
                (1 - γ) * (if xorSet u S i = z1 i then (1 : ℝ) else 0) =
              (1 - γ) * (if i ∈ S then (1 : ℝ) else 0) := by
            intro i hi
            have hne : u i ≠ z1 i := (Finset.mem_filter.mp hi).2.symm
            have hnot : (!u i) = z1 i := (bool_eq_not_of_ne hne.symm).symm
            unfold xorSet; by_cases hiS : i ∈ S <;> simp [hiS, hne, hnot]
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.sum_filter,
            Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcnt : ((D.filter (fun i => i ∈ S)).card : ℝ) ≤ (k : ℝ) := by
            have h1 : D.filter (fun i => i ∈ S) ⊆ S := fun i hi => (Finset.mem_filter.mp hi).2
            exact_mod_cast le_trans (Finset.card_le_card h1) hSc
          have hkd1 : (k : ℝ) / (D.card : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hDpos (by norm_num)]
            have : (2 * k : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast le_of_lt (Nat.lt_of_not_ge hle2k)
            linarith
          have hkd2 : (k : ℝ) / (D.card : ℝ) ≤ (k : ℝ) / (d : ℝ) := by
            rw [div_le_div_iff₀ hDpos hdpos]
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hDge) (Nat.cast_nonneg k)
          have hacc : (1 : ℝ) / (D.card : ℝ) * ((1 - γ) * ((D.filter (fun i => i ∈ S)).card : ℝ)) ≤
              (1 - γ) * ((k : ℝ) / (D.card : ℝ)) := by
            have h1 : (1 - γ) * ((D.filter (fun i => i ∈ S)).card : ℝ) ≤ (1 - γ) * (k : ℝ) :=
              mul_le_mul_of_nonneg_left hcnt h1γ
            have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (one_div_pos.mpr hDpos))
            have h3 : (1 : ℝ) / (D.card : ℝ) * ((1 - γ) * (k : ℝ)) = (1 - γ) * ((k : ℝ) / (D.card : ℝ)) := by ring
            linarith
          have hvBound : (1 - γ) * ((k : ℝ) / (D.card : ℝ)) ≤ (1 - vDeb) / 2 := by
            have hmul2 : 2 * ((k : ℝ) / (D.card : ℝ)) ≤ 2 * (k : ℝ) / (d : ℝ) := by
              rw [mul_div_assoc]; linarith
            have hmax : vDeb ≤ 1 - (1 - γ) * (2 * ((k : ℝ) / (D.card : ℝ))) := by
              apply max_le
              · nlinarith
              · have := mul_le_mul_of_nonneg_left hmul2 h1γ; linarith
            linarith
          linarith
    dsimp only [debate1QueryProt]
    rw [debateAccProb_pureP0]
    calc
      ∑ a, μ1.w a * (debate1QueryVerifier P k (runTranscript (μ1.strat a) (pureP0Strat u))).accProb γ u S
          ≤ ∑ a, μ1.w a * ((1 - vDeb) / 2) :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpoint (μ1.strat a)) (hμ1.1 a)
      _ = (1 - vDeb) / 2 := by rw [← Finset.sum_mul, hμ1.2, one_mul]

/-- Complete `MainTheorem1Spec (1b-i)` exact 1-query Debate minimax assembly. -/
theorem main_thm_1b_debate {n k d : ℕ} (P : PromisePair n) (γ : ℝ)
    (hP : P.Valid) (hd1 : 1 ≤ d) (hsep : P.HasExactSep d) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    let vDeb := max γ (1 - (1 - γ) * (2 * (k : ℝ) / (d : ℝ)))
    (∀ (R : ℕ) (Msg : Type) (prot : DebateProtocol n Msg R) (Δ : ℝ),
      prot.Valid P 1 → DebateAchievesGap P k γ prot Δ → Δ ≤ vDeb) ∧
    (∃ prot : DebateProtocol n (BitVecN n) 1,
      prot.Valid P 1 ∧ DebateAchievesGap P k γ prot vDeb) :=
  ⟨fun _ _ prot Δ hprot hgap => debate_1query_upper P γ hP hd1 hsep hγ0 hγ1 prot Δ hprot hgap,
   ⟨debate1QueryProt P k, debate_1query_lower P γ hP hd1 hsep.1 hγ0 hγ1⟩⟩

lemma pvgAchievesGap_mono {n : ℕ} {P : PromisePair n} {k : ℕ} {γ : ℝ} {T : OracleTree n}
    {Δ1 Δ2 : ℝ} (hle : Δ1 ≤ Δ2) (h : PVGAchievesGap P k γ T Δ2) :
    PVGAchievesGap P k γ T Δ1 := by
  rcases h with ⟨c, s, hc, hs, hcs⟩
  exact ⟨c, s, hc, hs, le_trans hle hcs⟩

lemma sensitiveBlocks_nonempty_of_instancePromise_valid {n : ℕ} {f : BitVecN n → Bool}
    {z : BitVecN n} (hV : (instancePromise f z).Valid) :
    (sensitiveBlocks f z).Nonempty := by
  obtain ⟨u, hu⟩ := hV.1
  refine ⟨disagreeSet u z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have huEq : xorSet z (disagreeSet u z) = u := by
    funext i; unfold xorSet; by_cases h : u i = z i
    · simp [disagreeSet, h]
    · have hne : (!z i) = u i := (bool_eq_not_of_ne h).symm
      simp [disagreeSet, h, hne]
  rw [huEq]
  exact (Finset.mem_filter.mp hu).2

/-- Universal uniform-query PVG floor `(d_z - 2k) / n` whenever `d_z ≥ 2k + 1`. -/
theorem pvg_uniform_floor {n k d : ℕ} (f : BitVecN n → Bool) (z : BitVecN n)
    (hn : 0 < n) (hV : (instancePromise f z).Valid) (hsep : (instancePromise f z).HasExactSep d)
    (hd : 2 * k + 1 ≤ d) :
    ∃ T : OracleTree n, T.Valid ∧ T.queryDepth ≤ 1 ∧
      PVGAchievesGap (instancePromise f z) k 0 T (((d : ℝ) - 2 * (k : ℝ)) / (n : ℝ)) := by
  have hB : (sensitiveBlocks f z).Nonempty := sensitiveBlocks_nonempty_of_instancePromise_valid hV
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let p : Fin n → ℝ := fun _ => (1 : ℝ) / (n : ℝ)
  have hpr : FBSPrimalFeasible p p :=
    ⟨⟨fun _ => by positivity, by simp [p, Finset.sum_const, mul_inv_cancel₀ (ne_of_gt hnpos)]⟩,
     fun _ => ⟨by positivity, le_rfl⟩⟩
  obtain ⟨hTV, hTdep, hTgap⟩ := pvg_1query_realize f z hB 0 le_rfl zero_le_one p p hpr
  refine ⟨pvgVerifierOfPR z p p, hTV, hTdep, pvgAchievesGap_mono ?_ hTgap⟩
  have hkf : kyFanNorm k p ≤ (k : ℝ) / (n : ℝ) := by
    unfold kyFanNorm
    refine Finset.sup'_le _ _ fun S hS => ?_
    have hSc : (S.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast (mem_powersetLe.mp hS).2
    simp only [p, Finset.sum_const, nsmul_eq_mul, one_div]
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hSc (le_of_lt hnpos)
  have htrim : ∀ B ∈ sensitiveBlocks f z, ((d : ℝ) - (k : ℝ)) / (n : ℝ) ≤ trimSum k p B := by
    intro B hBm
    have hBge : d ≤ B.card := by
      have hu0 : xorSet z B ∈ (instancePromise f z).D0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hBm).2⟩
      have hdist : hammingDist (xorSet z B) z = B.card := by
        have hdis : disagreeSet (xorSet z B) z = B := by
          ext i; unfold disagreeSet xorSet; by_cases hi : i ∈ B <;> simp [hi]
        unfold hammingDist; rw [hdis]
      rw [← hdist]
      exact hsep.1 (xorSet z B) hu0 z (Finset.mem_singleton_self z)
    unfold trimSum
    refine Finset.le_inf' _ _ fun S hS => ?_
    rcases mem_powersetLe.mp hS with ⟨hSB, hSc⟩
    have hsdiff : d - k ≤ (B \ S).card := by
      have := Finset.card_sdiff_add_card_eq_card hSB; omega
    have hsdiffR : (d : ℝ) - (k : ℝ) ≤ ((B \ S).card : ℝ) := by
      have hkd : k ≤ d := by omega
      have hcast : ((d - k : ℕ) : ℝ) ≤ ((B \ S).card : ℝ) := by exact_mod_cast hsdiff
      rwa [Nat.cast_sub hkd] at hcast
    simp only [p, Finset.sum_const, nsmul_eq_mul, one_div]
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hsdiffR (le_of_lt hnpos)
  have hinf : ((d : ℝ) - (k : ℝ)) / (n : ℝ) ≤
      (sensitiveBlocks f z).inf' hB (fun B => 0 * (∑ i ∈ B, p i) + (1 - 0) * trimSum k p B) := by
    refine Finset.le_inf' hB _ fun B hBm => ?_
    simpa using htrim B hBm
  unfold fbsPrimalObj
  have hdiff : ((d : ℝ) - 2 * (k : ℝ)) / (n : ℝ) =
      ((d : ℝ) - (k : ℝ)) / (n : ℝ) - (k : ℝ) / (n : ℝ) := by ring
  linarith

/-- Complete `MainTheorem1Spec (1a-ii)` feasibility dichotomy & uniform floor assembly. -/
theorem main_thm_1a_dichotomy {n k d : ℕ} (f : BitVecN n → Bool) (z : BitVecN n)
    (hn : 0 < n) (hV : (instancePromise f z).Valid) (hsep : (instancePromise f z).HasExactSep d) :
    ((∃ T : OracleTree n, ∃ Δ : ℝ, T.Valid ∧ T.queryDepth ≤ 1 ∧
        PVGAchievesGap (instancePromise f z) k 0 T Δ ∧ 0 < Δ) ↔ 2 * k + 1 ≤ d) ∧
    ((∃ (R : ℕ) (Msg : Type) (prot : DebateProtocol n Msg R) (Δ : ℝ),
        prot.Valid (instancePromise f z) 1 ∧
        DebateAchievesGap (instancePromise f z) k 0 prot Δ ∧ 0 < Δ) ↔ 2 * k + 1 ≤ d) ∧
    (2 * k + 1 ≤ d →
      ∃ T : OracleTree n, T.Valid ∧ T.queryDepth ≤ 1 ∧
        PVGAchievesGap (instancePromise f z) k 0 T (((d : ℝ) - 2 * (k : ℝ)) / (n : ℝ))) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, pvg_uniform_floor f z hn hV hsep⟩
  · rintro ⟨T, Δ, hTV, hTdep, hgap, hpos⟩
    by_contra hlt
    have hle : d ≤ 2 * k := by omega
    obtain ⟨u, hu, v, hv, hdist⟩ := hsep.2
    have hle0 := pvg_impossibility_le_2k (instancePromise f z) T Δ hV
      ⟨u, hu, v, hv, hdist.symm ▸ hle⟩ hTV hTdep hgap
    linarith
  · intro hd
    obtain ⟨T, hTV, hTdep, hgap⟩ := pvg_uniform_floor f z hn hV hsep hd
    have hpos : 0 < ((d : ℝ) - 2 * (k : ℝ)) / (n : ℝ) := by
      apply div_pos _ (by exact_mod_cast hn)
      have : (2 * k + 1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    exact ⟨T, _, hTV, hTdep, hgap, hpos⟩
  · rintro ⟨R, Msg, prot, Δ, hprot, hgap, hpos⟩
    by_contra hlt
    have hle : d ≤ 2 * k := by omega
    obtain ⟨u, hu, v, hv, hdist⟩ := hsep.2
    have hle0 := debate_impossibility_le_2k (instancePromise f z) prot Δ hV
      ⟨u, hu, v, hv, hdist.symm ▸ hle⟩ hprot hgap
    linarith
  · intro hd
    have hd1 : 1 ≤ d := by omega
    obtain ⟨hprot, hgap⟩ := debate_1query_lower (k := k) (instancePromise f z) 0 hV hd1 hsep.1 le_rfl zero_le_one
    have hpos : 0 < max (0 : ℝ) (1 - (1 - 0) * (2 * (k : ℝ) / (d : ℝ))) := by
      refine lt_of_lt_of_le ?_ (le_max_right _ _)
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hlt : 2 * (k : ℝ) / (d : ℝ) < 1 := by
        rw [div_lt_one hdpos]; exact_mod_cast (by omega : 2 * k < d)
      linarith
    exact ⟨1, BitVecN n, debate1QueryProt (instancePromise f z) k, _, hprot, hgap, hpos⟩

end FaultTolerantOversight
