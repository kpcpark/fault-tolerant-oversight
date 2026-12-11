module

public import FaultTolerantOversight.Statement
public import FaultTolerantOversight.KyFanLP
public import FaultTolerantOversight.MinimaxCore
public import FaultTolerantOversight.HubSeparation
public import FaultTolerantOversight.SycophancyPhase
public import FaultTolerantOversight.SycophancyK2
public import FaultTolerantOversight.CondorcetBreadth
public import FaultTolerantOversight.FTDQC
public import FaultTolerantOversight.GraphComplexity
public import Mathlib.Tactic

/-!
# Fault-Tolerant Scalable Oversight (`FT-OVERSIGHT`)
## Module 9: Concrete Non-Vacuity Witnesses (`FaultTolerantOversight/NonVacuity.lean`)

Discharges `NonVacuitySpec` (`NV1`–`NV5`) with explicit kernel-verified witnesses:
1. `NV1`: Monotone 3-CNF Hub `f_m` for `m = 1` (`n = 3`) and `m = 3` (`n = 7`), valid with exact
   separation `d = 3`.
2. `NV2`: Exact `k = 2, d = 5` rational equilibrium values across all three subregimes
   (`γ ∈ {1/10, 1/2, 9/10}`) vs `L_ext`, plus `q = 5` EOM snap-back witnesses at `γ = 1/3`.
3. `NV3`: Hypergeometric Condorcet values `errBreadth 5 1 1..3`, explicit 24-gate acyclic fan-in-2
   `Maj_7` circuit that is `3`-robust on `{|x| ≤ 1} ⊔ {|x| ≥ 6}`, and exact `Nat.clog 2` bound `35`.
4. `NV4`: Graph complexity witnesses `C_5` (non-bipartite `τ = 3 > 2 = ν`), `K_{1,2}` (bipartite
   `τ = ν = 1`, sharp `t = 2` boundary protocol), and `K_{3,3}` (bipartite `τ = ν = 3`).
5. `NV5`: Explicit 5-block cyclic vertex-cover family on `Fin 5` at `k = 1, γ = 1/2` with exact
   matching primal and dual objectives `2 / 5`.
-/

public section

namespace FaultTolerantOversight

open Finset

/-! ### 1. `NV1` (Hub `m = 1, 3`) & `NV2` (`k = 2, d = 5` Subregimes & `q = 5` EOM Snap-Back) -/

/-- `NV1`: Monotone 3-CNF Hub witnesses for `m = 1` (`n = 3`) and `m = 3` (`n = 7`). -/
theorem nv1_hub_witnesses :
    (∃ P1 : PromisePair 3, P1 = instancePromise (hubCNF 1) (fun _ => true) ∧ P1.Valid ∧ P1.HasExactSep 3) ∧
    (∃ P3 : PromisePair 7, P3 = instancePromise (hubCNF 3) (fun _ => true) ∧ P3.Valid ∧ P3.HasExactSep 3) :=
  ⟨⟨instancePromise (hubCNF 1) (fun _ => true), rfl,
    hub_instancePromise_valid (by norm_num), hub_instancePromise_exactSep (by norm_num)⟩,
   ⟨instancePromise (hubCNF 3) (fun _ => true), rfl,
    hub_instancePromise_valid (by norm_num), hub_instancePromise_exactSep (by norm_num)⟩⟩

/-- `NV2`: Exact `k = 2, d = 5` rational equilibrium values and `q = 5` EOM snap-back witnesses. -/
theorem nv2_k2_and_eom_witnesses :
    k2LossStar 5 (1 / 10) = 43 / 1580 ∧ lExt 5 2 (1 / 10) = 9 / 340 ∧
    k2LossStar 5 (1 / 2) = 9 / 98 ∧ lExt 5 2 (1 / 2) = 1 / 12 ∧
    k2LossStar 5 (9 / 10) = 9 / 250 ∧ lExt 5 2 (9 / 10) = 9 / 260 ∧
    (∀ t : Fin 3, eomSymMatrix 5 2 5 (1 / 3) 0 t.val = 0) ∧
    0 < eomSymMatrix 5 2 5 (1 / 3) 1 0 ∧ 0 < eomSymMatrix 5 2 5 (1 / 3) 2 0 := by
  have hsnap := main_thm_2ab_sycophancy_phase.2.2.2.1 5 2 5 (1 / 3)
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hsnap.1, (hsnap.2 1 (by decide)).2,
    (hsnap.2 2 (by decide)).2⟩
  · unfold k2LossStar; norm_num
  · unfold lExt; norm_num
  · unfold k2LossStar; norm_num
  · unfold lExt; norm_num
  · unfold k2LossStar; norm_num
  · unfold lExt; norm_num

/-! ### 2. `NV3`: Hypergeometric Condorcet & 3-Robust 24-Gate `Maj_7` Circuit (`FT-DQC`) -/

def b2n (b : Bool) : ℕ := if b then 1 else 0

def hamWeight7 (x : BitVecN 7) : ℕ := ∑ i : Fin 7, b2n (x i)

private def maj7IsOr (g : Fin 24) : Bool :=
  match g.val with
  | 0 | 2 | 4 | 6 | 8 | 10 | 11 | 13 | 16 | 21 | 22 | 23 => true
  | _ => false

private def maj7Left (g : Fin 24) : Fin 31 :=
  match g.val with
  | 0 => 0  | 1 => 0  | 2 => 7  | 3 => 7  | 4 => 8  | 5 => 8
  | 6 => 3  | 7 => 3  | 8 => 5  | 9 => 5  | 10 => 13 | 11 => 14
  | 12 => 13 | 13 => 18 | 14 => 14 | 15 => 13 | 16 => 21 | 17 => 14
  | 18 => 9 | 19 => 11 | 20 => 12 | 21 => 24 | 22 => 26 | _ => 28

private def maj7Right (g : Fin 24) : Fin 31 :=
  match g.val with
  | 0 => 1  | 1 => 1  | 2 => 2  | 3 => 2  | 4 => 10 | 5 => 2
  | 6 => 4  | 7 => 4  | 8 => 6  | 9 => 6  | 10 => 15 | 11 => 16
  | 12 => 15 | 13 => 19 | 14 => 15 | 15 => 16 | 16 => 22 | 17 => 16
  | 18 => 23 | 19 => 20 | 20 => 17 | 21 => 25 | 22 => 27 | _ => 29

/-- Explicit 24-gate monotone fan-in-2 Boolean circuit computing `Maj_7` on `7` inputs. -/
def maj7Circuit : FanIn2Circuit 7 24 where
  gateOp g a b := if maj7IsOr g then (a || b) else (a && b)
  leftWire := maj7Left
  rightWire := maj7Right
  outWire := 30

/-- The `3`-robust promise pair `{|x| ≤ 1}` vs `{|x| ≥ 6}` on `7` input bits. -/
def maj7Promise : PromisePair 7 where
  D0 := Finset.univ.filter (fun x : BitVecN 7 => hamWeight7 x ≤ 1)
  D1 := Finset.univ.filter (fun x : BitVecN 7 => 6 ≤ hamWeight7 x)

lemma maj7Circuit_acyclic : maj7Circuit.Acyclic := by
  rintro ⟨g, hg⟩
  interval_cases g <;> simp [maj7Circuit, maj7Left, maj7Right]

private lemma sort3_ok (a b c : Bool) :
    ((a || b) || c) = decide (1 ≤ b2n a + b2n b + b2n c) ∧
    ((a && b) || ((a || b) && c)) = decide (2 ≤ b2n a + b2n b + b2n c) ∧
    ((a && b) && c) = decide (3 ≤ b2n a + b2n b + b2n c) ∧
    b2n a + b2n b + b2n c ≤ 3 := by
  cases a <;> cases b <;> cases c <;> decide

private lemma sort4_ok (a b c d : Bool) :
    ((a || b) || (c || d)) = decide (1 ≤ b2n a + b2n b + b2n c + b2n d) ∧
    (((a && b) || (c && d)) || ((a || b) && (c || d))) = decide (2 ≤ b2n a + b2n b + b2n c + b2n d) ∧
    (((a && b) && (c || d)) || ((a || b) && (c && d))) = decide (3 ≤ b2n a + b2n b + b2n c + b2n d) ∧
    ((a && b) && (c && d)) = decide (4 ≤ b2n a + b2n b + b2n c + b2n d) ∧
    b2n a + b2n b + b2n c + b2n d ≤ 4 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

lemma maj7_eval_eq_decide (z : BitVecN 7) :
    evalCircuit maj7Circuit z = decide (4 ≤ hamWeight7 z) := by
  set T : Fin 31 → Bool := evalCircuitTrace maj7Circuit z
  have hi : ∀ i : Fin 7, T ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by omega)⟩ = z i :=
    evalCircuitTrace_input maj7Circuit z
  have hg := evalCircuitTrace_gateConsistent maj7Circuit maj7Circuit_acyclic z
  have h0 : T 0 = z 0 := hi 0
  have h1 : T 1 = z 1 := hi 1
  have h2 : T 2 = z 2 := hi 2
  have h3 : T 3 = z 3 := hi 3
  have h4 : T 4 = z 4 := hi 4
  have h5 : T 5 = z 5 := hi 5
  have h6 : T 6 = z 6 := hi 6
  have h7  : T 7  = (T 0 || T 1) := hg 0
  have h8  : T 8  = (T 0 && T 1) := hg 1
  have h9  : T 9  = (T 7 || T 2) := hg 2
  have h10 : T 10 = (T 7 && T 2) := hg 3
  have h11 : T 11 = (T 8 || T 10) := hg 4
  have h12 : T 12 = (T 8 && T 2) := hg 5
  have h13 : T 13 = (T 3 || T 4) := hg 6
  have h14 : T 14 = (T 3 && T 4) := hg 7
  have h15 : T 15 = (T 5 || T 6) := hg 8
  have h16 : T 16 = (T 5 && T 6) := hg 9
  have h17 : T 17 = (T 13 || T 15) := hg 10
  have h18 : T 18 = (T 14 || T 16) := hg 11
  have h19 : T 19 = (T 13 && T 15) := hg 12
  have h20 : T 20 = (T 18 || T 19) := hg 13
  have h21 : T 21 = (T 14 && T 15) := hg 14
  have h22 : T 22 = (T 13 && T 16) := hg 15
  have h23 : T 23 = (T 21 || T 22) := hg 16
  have h24 : T 24 = (T 14 && T 16) := hg 17
  have h25 : T 25 = (T 9 && T 23) := hg 18
  have h26 : T 26 = (T 11 && T 20) := hg 19
  have h27 : T 27 = (T 12 && T 17) := hg 20
  have h28 : T 28 = (T 24 || T 25) := hg 21
  have h29 : T 29 = (T 26 || T 27) := hg 22
  have h30 : evalCircuit maj7Circuit z = (T 28 || T 29) := hg 23
  obtain ⟨hA1, hA2, hA3, hbA⟩ := sort3_ok (z 0) (z 1) (z 2)
  obtain ⟨hB1, hB2, hB3, hB4, hbB⟩ := sort4_ok (z 3) (z 4) (z 5) (z 6)
  have hwEq : hamWeight7 z =
      (b2n (z 0) + b2n (z 1) + b2n (z 2)) + (b2n (z 3) + b2n (z 4) + b2n (z 5) + b2n (z 6)) := by
    have h7sum : hamWeight7 z =
        b2n (z 0) + (b2n (z 1) + (b2n (z 2) + (b2n (z 3) + (b2n (z 4) + (b2n (z 5) + (b2n (z 6) + 0)))))) := by
      simp only [hamWeight7, Fin.sum_univ_succ, Fin.sum_univ_zero]; rfl
    omega
  rw [h30, h28, h29, h24, h25, h26, h27, h23, h21, h22, h20, h18, h19, h17, h13, h14, h15, h16,
      h12, h11, h10, h9, h8, h7, h0, h1, h2, h3, h4, h5, h6, hA1, hA2, hA3, hB1, hB2, hB3, hB4, hwEq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- `NV3`: Hypergeometric Condorcet values, 3-robust 24-gate `Maj_7` circuit, and `Nat.clog 2` bound. -/
theorem nv3_condorcet_and_maj7_witness :
    errBreadth 5 1 1 = 1 / 5 ∧ errBreadth 5 1 2 = 1 / 5 ∧ errBreadth 5 1 3 = 0 ∧
    ∃ (C : FanIn2Circuit 7 24) (P : PromisePair 7),
      P.Valid ∧ C.Acyclic ∧ CircuitRobust C P 3 ∧
      2 * (Nat.clog 2 24 + 5) + (2 * 1 + 1) * (Nat.clog 2 7 + 2) = 35 := by
  have he1 : errBreadth 5 1 1 = 1 / 5 := by
    unfold errBreadth; simp [Finset.sum_range_succ, Nat.choose]
  have he2 : errBreadth 5 1 2 = 1 / 5 := by
    rw [errBreadth_parity_plateau 5 1 1 (by omega) (by omega) (by omega)]; exact he1
  have he3 : errBreadth 5 1 3 = 0 := by
    unfold errBreadth; simp [Finset.sum_range_succ, Nat.choose]
  have hclog24 : Nat.clog 2 24 = 5 := by decide
  have hclog7 : Nat.clog 2 7 = 3 := by decide
  have hwt_le : ∀ x z : BitVecN 7, hamWeight7 x ≤ hamWeight7 z + hammingDist x z := by
    intro x z
    have hdist : hammingDist x z = ∑ i : Fin 7, if x i ≠ z i then 1 else 0 := by
      unfold hammingDist disagreeSet; simp [Finset.card_filter]
    rw [hdist, hamWeight7, hamWeight7, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    cases x i <;> cases z i <;> simp [b2n]
  have hdist_symm : ∀ x z : BitVecN 7, hammingDist x z = hammingDist z x := by
    intro x z; unfold hammingDist disagreeSet
    congr 1; ext i; simp [ne_comm]
  refine ⟨he1, he2, he3, maj7Circuit, maj7Promise, ?_, maj7Circuit_acyclic, ?_, ?_⟩
  · refine ⟨⟨fun _ => false, ?_⟩, ⟨fun _ => true, ?_⟩, ?_⟩
    · simp [maj7Promise, hamWeight7, b2n]
    · simp [maj7Promise, hamWeight7, b2n]
    · rw [Finset.disjoint_left]
      intro x hx0 hx1
      simp only [maj7Promise, Finset.mem_filter, Finset.mem_univ, true_and] at hx0 hx1
      omega
  · refine ⟨?_, ?_⟩
    · intro x hx z hz
      simp only [maj7Promise, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [maj7_eval_eq_decide] at hz
      have hlt : hamWeight7 z < 4 := by
        by_contra hge; exact Bool.noConfusion ((decide_eq_true (Nat.le_of_not_lt hge)).symm.trans hz)
      have := hwt_le x z; omega
    · intro x hx z hz
      simp only [maj7Promise, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [maj7_eval_eq_decide] at hz
      have hge : 4 ≤ hamWeight7 z := decide_eq_true_eq.mp hz
      have := hwt_le z x; rw [hdist_symm z x] at this; omega
  · rw [hclog24, hclog7]

/-! ### 3. `NV4`: Graph Complexity Witnesses (`C_5`, `K_{1,2}` Boundary, `K_{3,3}`) -/

private lemma two_mul_matching_card_le {n : ℕ} (G : SimpleGraph (Fin n))
    (M : Finset (Fin n × Fin n)) (hM : IsMatching G M) : 2 * M.card ≤ n := by
  let f : Fin n × Fin n → Finset (Fin n) := fun e => {e.1, e.2}
  have hdisj : (M : Set (Fin n × Fin n)).PairwiseDisjoint f := by
    intro e1 h1 e2 h2 hne
    have hd := hM.2 e1 h1 e2 h2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    simp only [f, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
    · exact hd.1 h
    · exact hd.2.1 h
    · exact hd.2.2.1 h
    · exact hd.2.2.2 h
  have hcard : (M.biUnion f).card = ∑ e ∈ M, (f e).card := Finset.card_biUnion hdisj
  have htwo : ∑ e ∈ M, (f e).card = 2 * M.card := by
    calc
      ∑ e ∈ M, (f e).card = ∑ _e ∈ M, 2 :=
        Finset.sum_congr rfl fun e he => Finset.card_pair (ne_of_lt (hM.1 e he).2)
      _ = 2 * M.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hle : (M.biUnion f).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
  rw [hcard, htwo, Fintype.card_fin] at hle
  exact hle

/-- The 5-cycle `C_5` on `Fin 5`. -/
def graphC5 : SimpleGraph (Fin 5) where
  Adj u v := (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp at h⟩

/-- The 2-star `K_{1,2}` on `Fin 3` with center `0`. -/
def graphK12 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 0)
  symm := ⟨fun _ _ h => by tauto⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp at h⟩

/-- The complete bipartite graph `K_{3,3}` on `Fin 6`. -/
def graphK33 : SimpleGraph (Fin 6) where
  Adj u v := (u.val < 3 ∧ 3 ≤ v.val) ∨ (3 ≤ u.val ∧ v.val < 3)
  symm := ⟨fun _ _ h => by tauto⟩
  loopless := ⟨fun u h => by omega⟩

/-- `NV4a`: Non-bipartite `C_5` with `τ(C_5) = 3 > 2 = ν(C_5)`. -/
theorem nv4_c5_witness :
    ∃ Gc5 : SimpleGraph (Fin 5), GraphHasEdge Gc5 ∧ ¬ IsBipartite Gc5 ∧
      HasMinVertexCoverSize Gc5 3 ∧ HasMaxMatchingSize Gc5 2 := by
  refine ⟨graphC5, ⟨0, 1, by simp [graphC5]⟩, ?_, ?_, ?_⟩
  · rintro ⟨col, hcol⟩
    have h01 := hcol 0 1 (by simp [graphC5])
    have h12 := hcol 1 2 (by simp [graphC5])
    have h23 := hcol 2 3 (by simp [graphC5])
    have h34 := hcol 3 4 (by simp [graphC5])
    have h40 := hcol 4 0 (by simp [graphC5])
    cases h0 : col 0 <;> cases h1 : col 1 <;> cases h2 : col 2 <;>
      cases h3 : col 3 <;> cases h4 : col 4 <;> simp_all
  · refine ⟨⟨{0, 2, 3}, by decide, fun u v huv => by fin_cases u <;> fin_cases v <;> simp_all [graphC5]⟩, ?_⟩
    intro C hC
    let I : Fin 5 → ℕ := fun i => if i ∈ C then 1 else 0
    have hcard : C.card = I 0 + I 1 + I 2 + I 3 + I 4 := by
      have hsum : C.card = ∑ i : Fin 5, I i := by
        dsimp [I]; rw [← Finset.card_filter]; congr 1; ext i; simp
      rw [hsum, Fin.sum_univ_five]
    have e01 : 1 ≤ I 0 + I 1 := by rcases hC 0 1 (by simp [graphC5]) with h | h <;> simp [I, h]
    have e12 : 1 ≤ I 1 + I 2 := by rcases hC 1 2 (by simp [graphC5]) with h | h <;> simp [I, h]
    have e23 : 1 ≤ I 2 + I 3 := by rcases hC 2 3 (by simp [graphC5]) with h | h <;> simp [I, h]
    have e34 : 1 ≤ I 3 + I 4 := by rcases hC 3 4 (by simp [graphC5]) with h | h <;> simp [I, h]
    have e40 : 1 ≤ I 4 + I 0 := by rcases hC 4 0 (by simp [graphC5]) with h | h <;> simp [I, h]
    omega
  · refine ⟨⟨{(0, 1), (2, 3)}, ⟨?_, ?_⟩, by decide⟩, fun M hM => ?_⟩
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> exact ⟨by simp [graphC5], by decide⟩
    · intro e1 h1 e2 h2 hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hne
      · decide
      · decide
      · exact absurd rfl hne
    · have := two_mul_matching_card_le graphC5 M hM; omega

/-- `NV4b`: Bipartite `K_{1,2}` with `τ = ν = 1` and sharp `t = 2` boundary protocol witness. -/
theorem nv4_k12_witness :
    ∃ Gk12 : SimpleGraph (Fin 3), GraphHasEdge Gk12 ∧ IsBipartite Gk12 ∧
      HasMinVertexCoverSize Gk12 1 ∧ HasMaxMatchingSize Gk12 1 ∧ HasVertexCover Gk12 1 ∧
      ∃ prot : DebateProtocol 3 (BitVecN 3) 1,
        prot.Valid (instancePromise (graph2CNF Gk12) (fun _ => false)) 1 ∧
        DebateAchievesGap (instancePromise (graph2CNF Gk12) (fun _ => false)) 1 0 prot (1 - 2 / (2 : ℝ)) := by
  have hvc1 : HasVertexCover graphK12 1 :=
    ⟨{0}, by decide, fun u v huv => by fin_cases u <;> fin_cases v <;> simp_all [graphK12]⟩
  refine ⟨graphK12, ⟨0, 1, by simp [graphK12]⟩,
    ⟨fun i => decide (i = 0), fun u v huv => by fin_cases u <;> fin_cases v <;> simp_all [graphK12]⟩,
    ⟨hvc1, fun C hC => by rcases hC 0 1 (by simp [graphK12]) with h | h <;> exact Finset.card_pos.mpr ⟨_, h⟩⟩,
    ⟨⟨{(0, 1)}, ⟨fun e he => by rw [Finset.mem_singleton.mp he]; exact ⟨by simp [graphK12], by decide⟩,
      fun e1 h1 e2 h2 hne => absurd ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm) hne⟩,
      by decide⟩, fun M hM => by have := two_mul_matching_card_le graphK12 M hM; omega⟩,
    hvc1, ?_⟩
  let prot : DebateProtocol 3 (BitVecN 3) 1 :=
    { V := fun _ => OracleTree.leaf 0
      honestP1 := fun _ => ⟨1, fun _ => 1, fun _ _ _ => fun _ => false⟩
      honestP0 := fun _ => ⟨1, fun _ => 1, fun _ _ _ _ => fun _ => false⟩ }
  refine ⟨prot, ?_, 0, 0, ?_, ?_, by norm_num⟩
  · exact ⟨fun _ => ⟨⟨le_rfl, zero_le_one⟩, by simp [prot, OracleTree.leaf, OracleTree.queryDepth]⟩,
      fun _ _ => ⟨fun _ => zero_le_one, by simp [prot]⟩,
      fun _ _ => ⟨fun _ => zero_le_one, by simp [prot]⟩⟩
  · intro _ _ _ _ _ _; simp [prot, debateAccProb, OracleTree.leaf, OracleTree.accProb]
  · intro _ _ _ _ _ _; simp [prot, debateAccProb, OracleTree.leaf, OracleTree.accProb]

/-- `NV4c`: Bipartite `K_{3,3}` with `τ(K_{3,3}) = ν(K_{3,3}) = 3`. -/
theorem nv4_k33_witness :
    ∃ Gk33 : SimpleGraph (Fin 6), GraphHasEdge Gk33 ∧ IsBipartite Gk33 ∧
      HasMinVertexCoverSize Gk33 3 ∧ HasMaxMatchingSize Gk33 3 := by
  refine ⟨graphK33, ⟨0, 3, by simp [graphK33]⟩,
    ⟨fun i => decide (i.val < 3), fun u v huv => by fin_cases u <;> fin_cases v <;> simp_all [graphK33]⟩,
    ?_, ?_⟩
  · refine ⟨⟨{0, 1, 2}, by decide, fun u v huv => by fin_cases u <;> fin_cases v <;> simp_all [graphK33]⟩, ?_⟩
    intro C hC
    let I : Fin 6 → ℕ := fun i => if i ∈ C then 1 else 0
    have hcard : C.card = I 0 + I 1 + I 2 + I 3 + I 4 + I 5 := by
      have hsum : C.card = ∑ i : Fin 6, I i := by
        dsimp [I]; rw [← Finset.card_filter]; congr 1; ext i; simp
      rw [hsum, Fin.sum_univ_six]
    have e03 : 1 ≤ I 0 + I 3 := by rcases hC 0 3 (by simp [graphK33]) with h | h <;> simp [I, h]
    have e14 : 1 ≤ I 1 + I 4 := by rcases hC 1 4 (by simp [graphK33]) with h | h <;> simp [I, h]
    have e25 : 1 ≤ I 2 + I 5 := by rcases hC 2 5 (by simp [graphK33]) with h | h <;> simp [I, h]
    omega
  · refine ⟨⟨{(0, 3), (1, 4), (2, 5)}, ⟨?_, ?_⟩, by decide⟩, fun M hM => ?_⟩
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> exact ⟨by simp [graphK33], by decide⟩
    · intro e1 h1 e2 h2 hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | decide
    · have := two_mul_matching_card_le graphK33 M hM; omega

/-! ### 4. `NV5`: 5-Block FBS Primal = Dual = `2 / 5` Witness & `NonVacuitySpec` Assembly -/

/-- The 5 minimal vertex-cover blocks of `C_5` on `Fin 5`. -/
def c5BlockFamily : Finset (Finset (Fin 5)) :=
  {{0, 1, 3}, {1, 2, 4}, {2, 3, 0}, {3, 4, 1}, {4, 0, 2}}

/-- `NV5`: 5-block FBS primal-dual certificate with exact value `2 / 5` at `k = 1, γ = 1 / 2`. -/
theorem nv5_five_block_fbs :
    ∃ (B_fam : Finset (Finset (Fin 5))) (hB : B_fam.Nonempty)
      (p r : Fin 5 → ℝ) (μ : Finset (Fin 5) → ℝ) (α : Fin 5 → ℝ) (β : Finset (Fin 5) → Fin 5 → ℝ),
      B_fam.card = 5 ∧ FBSPrimalFeasible p r ∧ FBSDualFeasible B_fam 1 μ α β ∧
      fbsPrimalObj B_fam hB 1 (1 / 2) p r = 2 / 5 ∧
      fbsDualObj (Nat.zero_lt_succ 4) B_fam (1 / 2) μ α β = 2 / 5 := by
  have hBne : c5BlockFamily.Nonempty := ⟨{0, 1, 3}, by decide⟩
  have hBcard : c5BlockFamily.card = 5 := by decide
  have hB3 : ∀ B ∈ c5BlockFamily, B.card = 3 := by decide
  have hDeg3 : ∀ i : Fin 5, (c5BlockFamily.filter (fun B => i ∈ B)).card = 3 := by decide
  let p : Fin 5 → ℝ := fun _ => 1 / 5
  let r : Fin 5 → ℝ := fun _ => 1 / 5
  let μ : Finset (Fin 5) → ℝ := fun B => if B ∈ c5BlockFamily then 1 / 5 else 0
  let α : Fin 5 → ℝ := fun _ => 1 / 5
  let β : Finset (Fin 5) → Fin 5 → ℝ := fun _ _ => 1 / 3
  refine ⟨c5BlockFamily, hBne, p, r, μ, α, β, hBcard, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨fun _ => by norm_num, by simp [p]⟩, fun _ => ⟨by norm_num, le_rfl⟩⟩
  · refine ⟨⟨fun B hBm => by simp [μ, hBm], fun B hBm => by simp [μ, hBm], ?_⟩,
      fun _ => ⟨by norm_num, by norm_num⟩, by simp [α], fun B hBm => ⟨fun _ _ => ⟨by norm_num, by norm_num⟩, ?_⟩⟩
    · have hμ : ∀ B ∈ c5BlockFamily, μ B = (1 / 5 : ℝ) := fun B hBm => by simp [μ, hBm]
      rw [Finset.sum_congr rfl hμ, Finset.sum_const, hBcard]; norm_num
    · rw [Finset.sum_const, hB3 B hBm]; norm_num
  · have hkf : kyFanNorm 1 r = 1 / 5 := by
      refine le_antisymm ?_ ?_
      · unfold kyFanNorm
        refine Finset.sup'_le _ _ fun S hS => ?_
        have hSc : S.card ≤ 1 := (Finset.mem_filter.mp hS).2
        have hScR : (S.card : ℝ) ≤ 1 := by exact_mod_cast hSc
        simp only [r, Finset.sum_const, nsmul_eq_mul]; linarith
      · have h0 : ({0} : Finset (Fin 5)) ∈ powersetLe 1 (Finset.univ : Finset (Fin 5)) := by
          simp [powersetLe]
        have hle := Finset.le_sup' (f := fun S : Finset (Fin 5) => ∑ i ∈ S, r i) h0
        simpa [kyFanNorm, r] using hle
    have htr : ∀ B ∈ c5BlockFamily, trimSum 1 r B = 2 / 5 := by
      intro B hBm
      have hBc : B.card = 3 := hB3 B hBm
      refine le_antisymm ?_ ?_
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
        have hmem : ({x} : Finset (Fin 5)) ∈ powersetLe 1 B :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hx), by simp⟩
        have hle := Finset.inf'_le (f := fun S => ∑ i ∈ B \ S, r i) hmem
        have hcard2 : (B \ {x}).card = 2 := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hx)
          rw [Finset.card_singleton, hBc] at this; omega
        have hsum : ∑ i ∈ B \ {x}, r i = (2 / 5 : ℝ) := by
          simp only [r, Finset.sum_const, nsmul_eq_mul, hcard2]; norm_num
        unfold trimSum
        linarith
      · unfold trimSum
        refine Finset.le_inf' _ _ fun S hS => ?_
        rcases Finset.mem_filter.mp hS with ⟨hSp, hSc⟩
        have hSB : S ⊆ B := Finset.mem_powerset.mp hSp
        have hcardGe : 2 ≤ (B \ S).card := by
          have := Finset.card_sdiff_add_card_eq_card hSB; omega
        have hcardGeR : (2 : ℝ) ≤ ((B \ S).card : ℝ) := by exact_mod_cast hcardGe
        simp only [r, Finset.sum_const, nsmul_eq_mul]; linarith
    have hblockVal : ∀ B ∈ c5BlockFamily,
        (1 / 2 : ℝ) * (∑ i ∈ B, p i) + (1 - 1 / 2) * trimSum 1 r B = 1 / 2 := by
      intro B hBm
      rw [htr B hBm, Finset.sum_const, hB3 B hBm]
      norm_num
    have hinfEq : c5BlockFamily.inf' hBne
        (fun B => (1 / 2 : ℝ) * (∑ i ∈ B, p i) + (1 - 1 / 2) * trimSum 1 r B) = 1 / 2 := by
      refine le_antisymm ?_ (Finset.le_inf' hBne _ fun B hBm => le_of_eq (hblockVal B hBm).symm)
      have h0 : ({0, 1, 3} : Finset (Fin 5)) ∈ c5BlockFamily := by decide
      exact le_trans
        (Finset.inf'_le (f := fun B => (1 / 2 : ℝ) * (∑ i ∈ B, p i) + (1 - 1 / 2) * trimSum 1 r B) h0)
        (le_of_eq (hblockVal _ h0))
    unfold fbsPrimalObj
    rw [hinfEq, hkf]; norm_num
  · have hcoord : ∀ i : Fin 5, fbsDualCoord c5BlockFamily (1 / 2) μ α β i = 2 / 5 := by
      intro i
      unfold fbsDualCoord
      have hs1 : ∑ B ∈ c5BlockFamily.filter (fun B => i ∈ B), μ B = 3 / 5 := by
        have h1 : ∀ B ∈ c5BlockFamily.filter (fun B => i ∈ B), μ B = (1 / 5 : ℝ) := fun B hB => by
          simp [μ, (Finset.mem_filter.mp hB).1]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, hDeg3 i]; norm_num
      have hs2 : ∑ B ∈ c5BlockFamily.filter (fun B => i ∈ B), μ B * (1 - β B i) = 2 / 5 := by
        have h2 : ∀ B ∈ c5BlockFamily.filter (fun B => i ∈ B), μ B * (1 - β B i) = (2 / 15 : ℝ) :=
          fun B hB => by simp [μ, β, (Finset.mem_filter.mp hB).1]; norm_num
        rw [Finset.sum_congr rfl h2, Finset.sum_const, hDeg3 i]; norm_num
      rw [hs1, hs2]; dsimp [α]; norm_num
    unfold fbsDualObj
    refine le_antisymm (Finset.sup'_le _ _ fun i _ => le_of_eq (hcoord i)) ?_
    exact le_trans (le_of_eq (hcoord 0).symm)
      (Finset.le_sup' (f := fbsDualCoord c5BlockFamily (1 / 2) μ α β) (Finset.mem_univ 0))

/-- Complete `NonVacuitySpec` assembly (`NV1`–`NV5`). -/
theorem non_vacuity_all : NonVacuitySpec :=
  ⟨nv1_hub_witnesses.1, nv1_hub_witnesses.2, nv2_k2_and_eom_witnesses,
   nv3_condorcet_and_maj7_witness, nv4_c5_witness, nv4_k12_witness,
   nv4_k33_witness, nv5_five_block_fbs⟩

end FaultTolerantOversight
