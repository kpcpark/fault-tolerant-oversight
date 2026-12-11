module

public import FaultTolerantOversight

/-!
# Standalone Specification Sanity & Edge-Case Checks (`scripts/specification_checks.lean`)

Machine-checked companion to `REVIEW_GUIDE.md` ("Specification Sanity Checks & Implicit Conventions"),
verifying:
1. Negative traps for `PromisePair.Valid`, `OracleTree.Valid`, `OracleTree.Deterministic`,
   `FanIn2Circuit.Acyclic`, and `GraphHasEdge` (empty `D0`, overlapping `D0 ∩ D1`, out-of-range
   leaf probabilities, non-deterministic `chance`/fractional leaves, cyclic gate wiring, and
   edgeless graphs are all formally refuted).
2. Positive structural checks on `hubCNF`, `concat4Bits`, `errBreadth`, and `padDisjointEdgeAdj`.
3. Worked-example rational evaluations across Main Theorems 1–4 (`Hub f_3` thresholds `γ* = 1/5`,
   `VoSA = 7/4`, `VoD = 7/3`; `k = 2, d = 5` three subregimes; `Maj_7` 35-bit bound).
4. Direct specification-lock reproductions for all six headline specs plus the master conjunction.
-/

public section

namespace FaultTolerantOversight.SpecChecks

open Finset

/-! ### 1. Negative Trap Counterexamples -/

theorem invalid_empty_D0 :
    let P : PromisePair 2 := { D0 := ∅, D1 := {fun _ => true} }
    ¬ P.Valid := by
  intro P h
  exact Finset.not_nonempty_empty h.1

theorem invalid_non_disjoint_promise :
    let z : BitVecN 2 := fun _ => true
    let P : PromisePair 2 := { D0 := {z}, D1 := {z} }
    ¬ P.Valid := by
  intro z P h
  have hd := Finset.disjoint_left.mp h.2.2 (show z ∈ P.D0 by simp [P])
  exact hd (by simp [P])

theorem invalid_negative_leaf_prob :
    ¬ (OracleTree.leaf (-1 : ℝ) : OracleTree 2).Valid := by
  simp [OracleTree.leaf, OracleTree.Valid]

theorem invalid_gt_one_leaf_prob :
    ¬ (OracleTree.leaf (2 : ℝ) : OracleTree 2).Valid := by
  simp [OracleTree.leaf, OracleTree.Valid]

theorem invalid_nondet_half_leaf :
    ¬ (OracleTree.leaf (1 / 2 : ℝ) : OracleTree 2).Deterministic := by
  simp [OracleTree.leaf, OracleTree.Deterministic]

theorem invalid_det_chance_node :
    ¬ (OracleTree.chance 1 (fun _ => (1 : ℝ)) (fun _ => OracleTree.leaf 1) : OracleTree 2).Deterministic := by
  simp [OracleTree.chance, OracleTree.Deterministic]

theorem invalid_cyclic_gate :
    let C : FanIn2Circuit 1 1 := {
      gateOp := fun _ a b => a && b
      leftWire := fun _ => ⟨1, by decide⟩
      rightWire := fun _ => ⟨0, by decide⟩
      outWire := ⟨1, by decide⟩
    }
    ¬ C.Acyclic := by
  intro C h
  have h0 := (h ⟨0, by decide⟩).1
  simp [C] at h0

theorem invalid_edgeless_graph :
    ¬ GraphHasEdge (⊥ : SimpleGraph (Fin 3)) := by
  rintro ⟨u, v, huv⟩
  exact huv

/-! ### 2. Positive Structural & Encoding Checks -/

theorem positive_hubCNF_m1_sensitive :
    hubCNF 1 (fun _ => true) = true ∧
    hubCNF 1 (xorSet (fun _ => true) (Finset.univ : Finset (Fin 3))) = false := by
  decide

theorem positive_concat4Bits_example :
    let m1 : Fin 1 → Bool := fun _ => true
    let m0 : Fin 1 → Bool := fun _ => false
    let r1 : Fin 1 → Bool := fun _ => false
    let r0 : Fin 1 → Bool := fun _ => true
    let tr := concat4Bits m1 m0 r1 r0
    tr ⟨0, by decide⟩ = true ∧
    tr ⟨1, by decide⟩ = false ∧
    tr ⟨2, by decide⟩ = false ∧
    tr ⟨3, by decide⟩ = true := by
  decide

theorem positive_errBreadth_d5_k1 :
    errBreadth 5 1 1 = 1 / 5 ∧
    errBreadth 5 1 2 = 1 / 5 ∧
    errBreadth 5 1 3 = 0 := by
  have h := nonVacuitySpec.2.2.2.1
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-! ### 3. Worked-Example Rational Thresholds -/

theorem worked_example_hub_m3_and_k2_d5 :
    -- Hub f_3 (m = 3, n = 7, k = 1): γ*_3 = 1/5, VoSA(γ=1/2) = 7/4, VoD(γ=0) = 7/3
    ((1 : ℝ) / (2 * 3 - 1) = 1 / 5) ∧
    (max ((1 + 2 * (1 / 2 : ℝ)) / 7) (1 / 2) = 1 / 2) ∧
    (max ((1 + 2 * (1 / 2 : ℝ)) / 7) (2 * (1 / 2 : ℝ) - 1) = 2 / 7) ∧
    ((1 / 2 : ℝ) / (2 / 7) = 7 / 4) ∧
    (((1 + 2 * (0 : ℝ)) / 3) / ((1 + 2 * (0 : ℝ)) / 7) = 7 / 3) ∧
    -- Judge-aware k = 2, d = 5 three-subregime strict Braess deepening (L* > L_ext)
    k2LossStar 5 (1 / 10) = 43 / 1580 ∧ lExt 5 2 (1 / 10) = 9 / 340 ∧
    (9 / 340 : ℝ) < 43 / 1580 ∧
    k2LossStar 5 (1 / 2) = 9 / 98 ∧ lExt 5 2 (1 / 2) = 1 / 12 ∧
    (1 / 12 : ℝ) < 9 / 98 ∧
    k2LossStar 5 (9 / 10) = 9 / 250 ∧ lExt 5 2 (9 / 10) = 9 / 260 ∧
    (9 / 260 : ℝ) < 9 / 250 ∧
    -- FT-DQC Maj_7 transcript budget: 2*(clog2 24 + 5) + 3*(clog2 7 + 2) = 35
    2 * (Nat.clog 2 24 + 5) + (2 * 1 + 1) * (Nat.clog 2 7 + 2) = 35 := by
  have hnv2 := nonVacuitySpec.2.2.1
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hnv2.1, hnv2.2.1, by norm_num, hnv2.2.2.1, hnv2.2.2.2.1, by norm_num,
    hnv2.2.2.2.2.1, hnv2.2.2.2.2.2.1, by norm_num, by decide⟩

/-! ### 4. Direct Specification-Lock Reproductions -/

example : FoundationSpec := foundationSpec
example : MainTheorem1Spec := mainTheorem1Spec
example : MainTheorem2Spec := mainTheorem2Spec
example : MainTheorem3Spec := mainTheorem3Spec
example : MainTheorem4Spec := mainTheorem4Spec
example : NonVacuitySpec := nonVacuitySpec
example : FaultTolerantOversightMasterSpec := faultTolerantOversightMasterSpec

end FaultTolerantOversight.SpecChecks

#eval IO.println "SPECIFICATION_CHECKS_PASS"
