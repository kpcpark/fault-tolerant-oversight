module

public import FaultTolerantOversight.Statement
public import FaultTolerantOversight.MinimaxCore
import Mathlib.Tactic

/-!
# Fault-Tolerant Scalable Oversight (`FT-OVERSIGHT`)
## Module 7: Fault-Tolerant Circuit Debate (`FT-DQC`) & Adaptive Deterministic Lower Bound (`FaultTolerantOversight/FTDQC.lean`)

Establishes `MainTheorem3Spec (3b)`:
1. Acyclic fan-in-2 Boolean circuit evaluation stabilization, trace gate-consistency, and
   `(2k + 1)`-robustness disagreement lower bounds.
2. Explicit 2-round deterministic 0-error `FT-DQC` protocol where both provers' gate-consistency
   challenges execute first (`0` oracle queries) and input-disagreement majority executes only if
   both traces are gate-consistent, using `≤ 2k + 1` oracle queries and
   `≤ 2 * (Nat.clog 2 s + 5) + (2k + 1) * (Nat.clog 2 n + 2)` transcript bit-queries.
3. Matching universal adaptive deterministic oracle-query lower bound `q ≥ 2k + 1` for every
   nonempty promise pair (`D0.Nonempty ∧ D1.Nonempty`) via on-the-fly budget coupling.
-/

@[expose] public section

namespace FaultTolerantOversight

open Finset

/-! ### 1. Acyclic Fan-In-2 Circuit Evaluation & Robustness Lemmas -/

lemma evalCircuitFuel_input {n s : ℕ} (C : FanIn2Circuit n s) (x : BitVecN n) (t : ℕ)
    (i : Fin n) :
    evalCircuitFuel C x t ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n s)⟩ = x i := by
  cases t with
  | zero => simp [evalCircuitFuel, i.isLt]
  | succ t' => simp [evalCircuitFuel, i.isLt]

lemma evalCircuitTrace_input {n s : ℕ} (C : FanIn2Circuit n s) (x : BitVecN n) (i : Fin n) :
    evalCircuitTrace C x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n s)⟩ = x i :=
  evalCircuitFuel_input C x s i

lemma evalCircuitFuel_stabilize {n s : ℕ} (C : FanIn2Circuit n s) (hA : C.Acyclic)
    (x : BitVecN n) :
    ∀ (t : ℕ) (w : Fin (n + s)), w.val < n + t →
      ∀ (t' : ℕ), t ≤ t' → evalCircuitFuel C x t' w = evalCircuitFuel C x t w := by
  intro t
  induction t with
  | zero =>
    intro w hw t' _
    have hwn : w.val < n := by omega
    cases t' with
    | zero => rfl
    | succ t'' => simp [evalCircuitFuel, hwn]
  | succ t0 ih =>
    intro w hw t' ht'
    rcases Nat.exists_eq_add_of_le ht' with ⟨d, rfl⟩
    cases d with
    | zero => simp
    | succ d' =>
      have hsucc : t0 + 1 + (d' + 1) = (t0 + 1 + d') + 1 := by omega
      rw [hsucc]
      by_cases hwn : w.val < n
      · simp [evalCircuitFuel, hwn]
      · simp only [evalCircuitFuel, hwn, ↓reduceDIte]
        set g : Fin s := ⟨w.val - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hwn) w.isLt⟩
        have hglt : g.val < t0 + 1 := by simp only [g]; omega
        have hL : (C.leftWire g).val < n + t0 := by
          have := (hA g).1; omega
        have hR : (C.rightWire g).val < n + t0 := by
          have := (hA g).2; omega
        rw [ih (C.leftWire g) hL (t0 + 1 + d') (by omega),
            ih (C.rightWire g) hR (t0 + 1 + d') (by omega)]

lemma evalCircuitTrace_gateConsistent {n s : ℕ} (C : FanIn2Circuit n s) (hA : C.Acyclic)
    (x : BitVecN n) :
    TraceGateConsistent C (evalCircuitTrace C x) := by
  cases s with
  | zero => intro g; exact Fin.elim0 g
  | succ s' =>
    intro g
    unfold evalCircuitTrace
    have hnot : ¬ (n + g.val < n) := by omega
    conv_lhs => simp only [evalCircuitTrace, evalCircuitFuel, hnot, ↓reduceDIte]
    have hg_eq : (⟨n + g.val - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hnot)
        (Nat.add_lt_add_left g.isLt n)⟩ : Fin (s' + 1)) = g := by
      ext; simp
    rw [hg_eq]
    have hL : (C.leftWire g).val < n + s' := by have := (hA g).1; have := g.isLt; omega
    have hR : (C.rightWire g).val < n + s' := by have := (hA g).2; have := g.isLt; omega
    have hstL := evalCircuitFuel_stabilize C hA x s' (C.leftWire g) hL (s' + 1) (Nat.le_succ s')
    have hstR := evalCircuitFuel_stabilize C hA x s' (C.rightWire g) hR (s' + 1) (Nat.le_succ s')
    change C.gateOp g (evalCircuitFuel C x s' (C.leftWire g)) (evalCircuitFuel C x s' (C.rightWire g)) =
      C.gateOp g (evalCircuitFuel C x (s' + 1) (C.leftWire g)) (evalCircuitFuel C x (s' + 1) (C.rightWire g))
    rw [hstL, hstR]

lemma trace_eq_evalCircuitTrace_of_gateConsistent {n s : ℕ} (C : FanIn2Circuit n s) (hA : C.Acyclic)
    (T : Fin (n + s) → Bool) (hcon : TraceGateConsistent C T) :
    T = evalCircuitTrace C (fun i : Fin n => T ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n s)⟩) := by
  let z : BitVecN n := fun i => T ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n s)⟩
  have hpoint : ∀ (m : ℕ) (w : Fin (n + s)), w.val < m → T w = evalCircuitTrace C z w := by
    intro m
    induction m with
    | zero => intro w hw; omega
    | succ m' ih =>
      intro w hw
      by_cases hwn : w.val < n
      · have h1 := evalCircuitTrace_input C z ⟨w.val, hwn⟩
        simpa [z] using h1.symm
      · set g : Fin s := ⟨w.val - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hwn) w.isLt⟩
        have hw_eq : w = ⟨n + g.val, Nat.add_lt_add_left g.isLt n⟩ := by
          ext; simp only [g]; omega
        rw [hw_eq, hcon g, evalCircuitTrace_gateConsistent C hA z g]
        have hL : (C.leftWire g).val < m' := by have := (hA g).1; simp only [g] at *; omega
        have hR : (C.rightWire g).val < m' := by have := (hA g).2; simp only [g] at *; omega
        rw [ih (C.leftWire g) hL, ih (C.rightWire g) hR]
  funext w
  exact hpoint (n + s) w w.isLt

lemma evalCircuit_D1_eq_true {n s k : ℕ} (C : FanIn2Circuit n s) (P : PromisePair n)
    (hrob : CircuitRobust C P (2 * k + 1)) {x : BitVecN n} (hx : x ∈ P.D1) :
    evalCircuit C x = true := by
  by_contra hne
  have hfalse : evalCircuit C x = false := Bool.eq_false_iff.mpr hne
  have hdist := hrob.1 x hx x hfalse
  have h0 : hammingDist x x = 0 := by simp [hammingDist, disagreeSet]
  omega

lemma evalCircuit_D0_eq_false {n s k : ℕ} (C : FanIn2Circuit n s) (P : PromisePair n)
    (hrob : CircuitRobust C P (2 * k + 1)) {x : BitVecN n} (hx : x ∈ P.D0) :
    evalCircuit C x = false := by
  by_contra hne
  have htrue : evalCircuit C x = true := Bool.eq_true_of_not_eq_false hne
  have hdist := hrob.2 x hx x htrue
  have h0 : hammingDist x x = 0 := by simp [hammingDist, disagreeSet]
  omega

/-! ### 2. Matching Adaptive Deterministic Lower Bound `q ≥ 2k + 1` (`MainTheorem3Spec (3b-2)`) -/

/-- On-the-fly budget coupling for any deterministic adaptive `OracleTree`:
    given query depth `≤ a1 + a0`, adversary can extend `(S1, S0)` within budgets `(a1, a0)`
    so that `(v, S1')` and `(u, S0')` induce identical outputs at `γ = 0`. -/
theorem det_tree_coupling_budget {n : ℕ} (v u : BitVecN n) (T : OracleTree n)
    (hdet : T.Deterministic) :
    ∀ (a1 a0 : ℕ) (S1 S0 Q : Finset (Fin n)),
      T.queryDepth ≤ a1 + a0 →
      (∀ j ∈ Q, xorSet v S1 j = xorSet u S0 j) →
      S1 ⊆ Q → S0 ⊆ Q →
      ∃ S1' S0' : Finset (Fin n),
        S1 ⊆ S1' ∧ S0 ⊆ S0' ∧
        S1'.card ≤ S1.card + a1 ∧ S0'.card ≤ S0.card + a0 ∧
        (∀ j ∈ Q, j ∈ S1' ↔ j ∈ S1) ∧ (∀ j ∈ Q, j ∈ S0' ↔ j ∈ S0) ∧
        T.accProb 0 v S1' = T.accProb 0 u S0' := by
  induction T with
  | mk op sub ih =>
    intro a1 a0 S1 S0 Q hdep hagree hS1Q hS0Q
    cases op with
    | leaf p =>
      exact ⟨S1, S0, Subset.refl _, Subset.refl _, Nat.le_add_right _ _, Nat.le_add_right _ _,
        fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, rfl⟩
    | chance m w =>
      exact False.elim hdet
    | query i =>
      have hdep_sub : ∀ o : Bool × Bool, OracleTree.queryDepth (sub o) + 1 ≤ a1 + a0 := by
        intro o
        simp only [OracleTree.queryDepth] at hdep
        rcases o with ⟨b1, b2⟩; cases b1 <;> cases b2 <;> omega
      by_cases hiQ : i ∈ Q
      · let b := xorSet v S1 i
        have hb0 : xorSet u S0 i = b := (hagree i hiQ).symm
        have hdep' : OracleTree.queryDepth (sub (false, b)) ≤ a1 + a0 := by
          have := hdep_sub (false, b); omega
        obtain ⟨S1', S0', h1sub, h0sub, h1c, h0c, h1Q, h0Q, heq⟩ :=
          ih (false, b) (hdet (false, b)) a1 a0 S1 S0 Q hdep' hagree hS1Q hS0Q
        refine ⟨S1', S0', h1sub, h0sub, h1c, h0c, h1Q, h0Q, ?_⟩
        have hx1 : xorSet v S1' i = b := by
          dsimp only [b]; unfold xorSet; simp only [h1Q i hiQ]
        have hx0 : xorSet u S0' i = b := by
          rw [← hb0]; unfold xorSet; simp only [h0Q i hiQ]
        simp only [OracleTree.accProb, zero_mul, zero_add, sub_zero, one_mul, hx1, hx0]
        exact heq
      · have hiS1 : i ∉ S1 := fun h => hiQ (hS1Q h)
        have hiS0 : i ∉ S0 := fun h => hiQ (hS0Q h)
        by_cases huv : v i = u i
        · let b := v i
          have hagree' : ∀ j ∈ insert i Q, xorSet v S1 j = xorSet u S0 j := by
            intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hjQ
            · unfold xorSet; simp [hiS1, hiS0, huv]
            · exact hagree j hjQ
          have hdep' : OracleTree.queryDepth (sub (false, b)) ≤ a1 + a0 := by
            have := hdep_sub (false, b); omega
          obtain ⟨S1', S0', h1sub, h0sub, h1c, h0c, h1Q, h0Q, heq⟩ :=
            ih (false, b) (hdet (false, b)) a1 a0 S1 S0 (insert i Q) hdep' hagree'
              (Subset.trans hS1Q (Finset.subset_insert i Q))
              (Subset.trans hS0Q (Finset.subset_insert i Q))
          refine ⟨S1', S0', h1sub, h0sub, h1c, h0c,
            fun j hj => h1Q j (Finset.mem_insert_of_mem hj),
            fun j hj => h0Q j (Finset.mem_insert_of_mem hj), ?_⟩
          have hx1 : xorSet v S1' i = b := by
            have : i ∉ S1' := by rw [h1Q i (Finset.mem_insert_self i Q)]; exact hiS1
            unfold xorSet b; simp [this]
          have hx0 : xorSet u S0' i = b := by
            have : i ∉ S0' := by rw [h0Q i (Finset.mem_insert_self i Q)]; exact hiS0
            unfold xorSet b; simp [this, huv]
          simp only [OracleTree.accProb, zero_mul, zero_add, sub_zero, one_mul, hx1, hx0]
          exact heq
        · have hne1 : (!v i) = u i := (bool_eq_not_of_ne (Ne.symm huv)).symm
          have hne0 : (!u i) = v i := (bool_eq_not_of_ne huv).symm
          have hpos : 1 ≤ a1 + a0 := by have := hdep_sub (false, true); omega
          by_cases ha1 : 1 ≤ a1
          · let b := u i
            have hagree' : ∀ j ∈ insert i Q, xorSet v (insert i S1) j = xorSet u S0 j := by
              intro j hj
              rcases Finset.mem_insert.mp hj with rfl | hjQ
              · unfold xorSet; simp [hiS0, hne1]
              · have hji : j ≠ i := fun h => hiQ (h ▸ hjQ)
                have hprev := hagree j hjQ
                unfold xorSet at hprev ⊢; simp [hji]; exact hprev
            have hdep' : OracleTree.queryDepth (sub (false, b)) ≤ (a1 - 1) + a0 := by
              have := hdep_sub (false, b); omega
            obtain ⟨S1', S0', h1sub, h0sub, h1c, h0c, h1Q, h0Q, heq⟩ :=
              ih (false, b) (hdet (false, b)) (a1 - 1) a0 (insert i S1) S0 (insert i Q) hdep'
                hagree' (Finset.insert_subset_insert i hS1Q)
                (Subset.trans hS0Q (Finset.subset_insert i Q))
            refine ⟨S1', S0', Subset.trans (Finset.subset_insert i S1) h1sub, h0sub, ?_, h0c, ?_, ?_, ?_⟩
            · rw [Finset.card_insert_of_notMem hiS1] at h1c; omega
            · intro j hj
              have hji : j ≠ i := fun h => hiQ (h ▸ hj)
              rw [h1Q j (Finset.mem_insert_of_mem hj)]; simp [hji]
            · intro j hj; exact h0Q j (Finset.mem_insert_of_mem hj)
            · have hi1' : i ∈ S1' := h1sub (Finset.mem_insert_self i S1)
              have hi0' : i ∉ S0' := by rw [h0Q i (Finset.mem_insert_self i Q)]; exact hiS0
              have hx1 : xorSet v S1' i = b := by unfold xorSet b; simp [hi1', hne1]
              have hx0 : xorSet u S0' i = b := by unfold xorSet b; simp [hi0']
              simp only [OracleTree.accProb, zero_mul, zero_add, sub_zero, one_mul, hx1, hx0]
              exact heq
          · have ha0 : 1 ≤ a0 := by omega
            let b := v i
            have hagree' : ∀ j ∈ insert i Q, xorSet v S1 j = xorSet u (insert i S0) j := by
              intro j hj
              rcases Finset.mem_insert.mp hj with rfl | hjQ
              · unfold xorSet; simp [hiS1, hne0]
              · have hji : j ≠ i := fun h => hiQ (h ▸ hjQ)
                have hprev := hagree j hjQ
                unfold xorSet at hprev ⊢; simp [hji]; exact hprev
            have hdep' : OracleTree.queryDepth (sub (false, b)) ≤ a1 + (a0 - 1) := by
              have := hdep_sub (false, b); omega
            obtain ⟨S1', S0', h1sub, h0sub, h1c, h0c, h1Q, h0Q, heq⟩ :=
              ih (false, b) (hdet (false, b)) a1 (a0 - 1) S1 (insert i S0) (insert i Q) hdep'
                hagree' (Subset.trans hS1Q (Finset.subset_insert i Q))
                (Finset.insert_subset_insert i hS0Q)
            refine ⟨S1', S0', h1sub, Subset.trans (Finset.subset_insert i S0) h0sub, h1c, ?_, ?_, ?_, ?_⟩
            · rw [Finset.card_insert_of_notMem hiS0] at h0c; omega
            · intro j hj; exact h1Q j (Finset.mem_insert_of_mem hj)
            · intro j hj
              have hji : j ≠ i := fun h => hiQ (h ▸ hj)
              rw [h0Q j (Finset.mem_insert_of_mem hj)]; simp [hji]
            · have hi1' : i ∉ S1' := by rw [h1Q i (Finset.mem_insert_self i Q)]; exact hiS1
              have hi0' : i ∈ S0' := h0sub (Finset.mem_insert_self i S0)
              have hx1 : xorSet v S1' i = b := by unfold xorSet b; simp [hi1']
              have hx0 : xorSet u S0' i = b := by unfold xorSet b; simp [hi0', hne0]
              simp only [OracleTree.accProb, zero_mul, zero_add, sub_zero, one_mul, hx1, hx0]
              exact heq

/-- **Matching Universal Adaptive Deterministic Lower Bound (`MainTheorem3Spec (3b-2)`):**
    For every promise pair with `D0.Nonempty ∧ D1.Nonempty`, 0-error deterministic Debate at `γ = 0`
    requires `q ≥ 2k + 1` oracle queries. -/
theorem ftdqc_det_lower_bound {n k q R : ℕ} {Msg : Type} (P : PromisePair n)
    (prot : DebateProtocol n Msg R)
    (hD0 : P.D0.Nonempty) (hD1 : P.D1.Nonempty)
    (hdet : prot.ValidDet P q) (hgap : DebateAchievesGap P k 0 prot 1) :
    2 * k + 1 ≤ q := by
  by_contra hlt
  have hqle : q ≤ k + k := by omega
  obtain ⟨u, hu⟩ := hD0
  obtain ⟨v, hv⟩ := hD1
  obtain ⟨hvalid, hVdet, hsup1, hsup0⟩ := hdet
  set μ1 := prot.honestP1 v
  set μ0 := prot.honestP0 u
  have hμ1V : μ1.Valid := hvalid.2.1 v hv
  have hμ0V : μ0.Valid := hvalid.2.2 u hu
  have h1eq : μ1.supportSize = 1 := hsup1 v hv
  have h0eq : μ0.supportSize = 1 := hsup0 u hu
  let i1 : Fin μ1.supportSize := ⟨0, by omega⟩
  let i0 : Fin μ0.supportSize := ⟨0, by omega⟩
  have hw1 : μ1.w i1 = 1 := by
    have hsum := hμ1V.2
    have huniv : (Finset.univ : Finset (Fin μ1.supportSize)) = {i1} := by
      ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext; have := j.isLt; simp only [i1]; omega
    rw [huniv, Finset.sum_singleton] at hsum; exact hsum
  have hw0 : μ0.w i0 = 1 := by
    have hsum := hμ0V.2
    have huniv : (Finset.univ : Finset (Fin μ0.supportSize)) = {i0} := by
      ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext; have := j.isLt; simp only [i0]; omega
    rw [huniv, Finset.sum_singleton] at hsum; exact hsum
  let τ := runTranscript (μ1.strat i1) (μ0.strat i0)
  let T := prot.V τ
  have hacc_eq : ∀ (x : BitVecN n) (S : Finset (Fin n)),
      debateAccProb prot.V 0 x S μ1 μ0 = T.accProb 0 x S := by
    intro x S
    unfold debateAccProb
    have hu1 : (Finset.univ : Finset (Fin μ1.supportSize)) = {i1} := by
      ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext; have := j.isLt; simp only [i1]; omega
    have hu0 : (Finset.univ : Finset (Fin μ0.supportSize)) = {i0} := by
      ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext; have := j.isLt; simp only [i0]; omega
    rw [hu1, Finset.sum_singleton, hu0, Finset.sum_singleton, hw1, hw0, one_mul, one_mul]
  obtain ⟨S1, S0, _, _, hS1c, hS0c, _, _, heq⟩ :=
    det_tree_coupling_budget v u T (hVdet τ) k k ∅ ∅ ∅
      (le_trans (hvalid.1 τ).2 hqle) (fun _ h => False.elim (Finset.notMem_empty _ h))
      (Finset.empty_subset _) (Finset.empty_subset _)
  simp only [Finset.card_empty, zero_add] at hS1c hS0c
  obtain ⟨c, s, hcomp, hsound, hcs⟩ := hgap
  have hc := hcomp v hv μ0 hμ0V S1 hS1c
  have hs := hsound u hu μ1 hμ1V S0 hS0c
  rw [hacc_eq v S1] at hc
  rw [hacc_eq u S0] at hs
  linarith

/-! ### 3. `BitQueryTree` Binary-Integer Reader Combinator -/

/-- Decode `w` little-endian bits from `tr` starting at `offset`. -/
def decodeBits {L : ℕ} (tr : Fin L → Bool) (offset : ℕ) : (w : ℕ) → (offset + w ≤ L) → ℕ
  | 0, _ => 0
  | w + 1, hle =>
    decodeBits tr offset w (by omega) + if tr ⟨offset + w, by omega⟩ then 2 ^ w else 0

/-- `BitQueryTree` combinator reading `w` transcript bits from `offset` and passing the decoded `ℕ`. -/
def readNatBits {L n : ℕ} (offset : ℕ) :
    (w : ℕ) → (offset + w ≤ L) → (ℕ → BitQueryTree L n) → BitQueryTree L n
  | 0, _, cont => cont 0
  | w + 1, hle, cont =>
    BitQueryTree.readBit ⟨offset + w, by omega⟩
      (readNatBits offset w (by omega) cont)
      (readNatBits offset w (by omega) (fun v => cont (v + 2 ^ w)))

lemma readNatBits_eval {L n : ℕ} (tr : Fin L → Bool) (x : BitVecN n) (S : Finset (Fin n))
    (offset : ℕ) :
    ∀ (w : ℕ) (hle : offset + w ≤ L) (cont : ℕ → BitQueryTree L n),
      (readNatBits offset w hle cont).eval tr x S =
        (cont (decodeBits tr offset w hle)).eval tr x S := by
  intro w
  induction w with
  | zero => intro hle cont; rfl
  | succ w' ih =>
    intro hle cont
    simp only [readNatBits, BitQueryTree.readBit, BitQueryTree.eval, decodeBits]
    cases hb : tr ⟨offset + w', by omega⟩
    · simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ih (by omega) cont
    · simp only [Bool.cond_true, ↓reduceIte]
      exact ih (by omega) (fun v => cont (v + 2 ^ w'))

lemma readNatBits_oracleQueriesOn {L n : ℕ} (tr : Fin L → Bool) (x : BitVecN n) (S : Finset (Fin n))
    (offset : ℕ) :
    ∀ (w : ℕ) (hle : offset + w ≤ L) (cont : ℕ → BitQueryTree L n),
      (readNatBits offset w hle cont).oracleQueriesOn tr x S =
        (cont (decodeBits tr offset w hle)).oracleQueriesOn tr x S := by
  intro w
  induction w with
  | zero => intro hle cont; rfl
  | succ w' ih =>
    intro hle cont
    simp only [readNatBits, BitQueryTree.readBit, BitQueryTree.oracleQueriesOn, decodeBits]
    cases hb : tr ⟨offset + w', by omega⟩
    · simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ih (by omega) cont
    · simp only [Bool.cond_true, ↓reduceIte]
      exact ih (by omega) (fun v => cont (v + 2 ^ w'))

lemma readNatBits_transcriptQueries_le {L n : ℕ} (offset : ℕ) :
    ∀ (w : ℕ) (hle : offset + w ≤ L) (cont : ℕ → BitQueryTree L n) (B : ℕ),
      (∀ v, (cont v).transcriptQueries ≤ B) →
      (readNatBits offset w hle cont).transcriptQueries ≤ w + B := by
  intro w
  induction w with
  | zero => intro hle cont B hB; simpa [readNatBits] using hB 0
  | succ w' ih =>
    intro hle cont B hB
    simp only [readNatBits, BitQueryTree.readBit, BitQueryTree.transcriptQueries,
      Bool.cond_false, Bool.cond_true]
    have h1 := ih (by omega) cont B hB
    have h2 := ih (by omega) (fun v => cont (v + 2 ^ w')) B (fun v => hB _)
    omega

lemma readNatBits_oracleQueries_le {L n : ℕ} (offset : ℕ) :
    ∀ (w : ℕ) (hle : offset + w ≤ L) (cont : ℕ → BitQueryTree L n) (Q : ℕ),
      (∀ v, (cont v).oracleQueries ≤ Q) →
      (readNatBits offset w hle cont).oracleQueries ≤ Q := by
  intro w
  induction w with
  | zero => intro hle cont Q hQ; exact hQ 0
  | succ w' ih =>
    intro hle cont Q hQ
    simp only [readNatBits, BitQueryTree.readBit, BitQueryTree.oracleQueries,
      Bool.cond_false, Bool.cond_true]
    have h1 := ih (by omega) cont Q hQ
    have h2 := ih (by omega) (fun v => cont (v + 2 ^ w')) Q (fun v => hQ _)
    omega

lemma decodeBits_testBit {L : ℕ} (tr : Fin L → Bool) (offset val : ℕ) :
    ∀ (w : ℕ) (hle : offset + w ≤ L),
      (∀ b (hb : b < w), tr ⟨offset + b, by omega⟩ = Nat.testBit val b) →
      decodeBits tr offset w hle = val % 2 ^ w := by
  intro w
  induction w with
  | zero => intro hle _; simp [decodeBits, Nat.mod_one]
  | succ w' ih =>
    intro hle hbits
    simp only [decodeBits]
    rw [ih (by omega) (fun b hb => hbits b (Nat.lt_succ_of_lt hb))]
    rw [hbits w' (Nat.lt_succ_self w')]
    have htb : (if Nat.testBit val w' = true then 2 ^ w' else 0) = 2 ^ w' * ((val / 2 ^ w') % 2) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hmod2 : (val / 2 ^ w') % 2 = 0 ∨ (val / 2 ^ w') % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      rcases hmod2 with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [htb, pow_succ]
    have h1 := Nat.div_add_mod val (2 ^ w')
    have h2 := Nat.div_add_mod (val / 2 ^ w') 2
    have hlt1 : val % 2 ^ w' < 2 ^ w' := Nat.mod_lt val (by positivity)
    have hsum_lt : val % 2 ^ w' + 2 ^ w' * ((val / 2 ^ w') % 2) < 2 ^ w' * 2 := by
      rcases Nat.mod_two_eq_zero_or_one (val / 2 ^ w') with h0 | h1m
      · simp [h0]; omega
      · simp [h1m]; omega
    have hdecomp : val = (2 ^ w' * 2) * ((val / 2 ^ w') / 2) +
        (val % 2 ^ w' + 2 ^ w' * ((val / 2 ^ w') % 2)) := by
      calc
        val = 2 ^ w' * (val / 2 ^ w') + val % 2 ^ w' := h1.symm
        _ = 2 ^ w' * (2 * ((val / 2 ^ w') / 2) + (val / 2 ^ w') % 2) + val % 2 ^ w' := by rw [h2]
        _ = _ := by ring
    conv_rhs => rw [hdecomp]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsum_lt]

lemma decodeBits_of_lt_pow {L : ℕ} (tr : Fin L → Bool) (offset val w : ℕ)
    (hle : offset + w ≤ L) (hlt : val < 2 ^ w)
    (hbits : ∀ b (hb : b < w), tr ⟨offset + b, by omega⟩ = Nat.testBit val b) :
    decodeBits tr offset w hle = val := by
  rw [decodeBits_testBit tr offset val w hle hbits]
  exact Nat.mod_eq_of_lt hlt

/-! ### 4. Explicit 2-Round Deterministic 0-Error `FT-DQC` Protocol (`MainTheorem3Spec (3b-1)`) -/

abbrev ftdqcBs (s : ℕ) : ℕ := Nat.clog 2 s
abbrev ftdqcBn (n : ℕ) : ℕ := Nat.clog 2 n
abbrev ftdqcLenR1 (s n k : ℕ) : ℕ := (1 + ftdqcBs s) + (2 * k + 1) * ftdqcBn n
abbrev ftdqcLenR0 (s : ℕ) : ℕ := 1 + ftdqcBs s
abbrev ftdqcLen (n s k : ℕ) : ℕ := (n + s) + (n + s) + ftdqcLenR1 s n k + ftdqcLenR0 s

/-- Prover 1 Round-2 structured payload: optional gate-consistency challenge on `m0` plus `2k + 1` input indices. -/
structure FTDQCResp1 (k : ℕ) where
  flag1 : Bool
  chalGate : ℕ
  coords : Fin (2 * k + 1) → ℕ

/-- Prover 0 Round-2 structured payload: optional gate-consistency challenge on `m1`. -/
structure FTDQCResp0 where
  flag0 : Bool
  chalGate : ℕ

/-- Bitstring encoder for honest Prover 1's Round-2 response block `Fin (ftdqcLenR1 s n k) → Bool`. -/
def encodeFTDQCResp1 (s n k : ℕ) (r1 : FTDQCResp1 k) : Fin (ftdqcLenR1 s n k) → Bool := fun pos =>
  let bs := ftdqcBs s
  let bn := ftdqcBn n
  let p := pos.val
  if p = 0 then r1.flag1
  else if p < 1 + bs then Nat.testBit r1.chalGate (p - 1)
  else
    let rem := p - (1 + bs)
    if _hbn : 0 < bn then
      if hj : rem / bn < 2 * k + 1 then Nat.testBit (r1.coords ⟨rem / bn, hj⟩) (rem % bn) else false
    else false

/-- Bitstring encoder for honest Prover 0's Round-2 response block `Fin (ftdqcLenR0 s) → Bool`. -/
def encodeFTDQCResp0 (s : ℕ) (r0 : FTDQCResp0) : Fin (ftdqcLenR0 s) → Bool := fun pos =>
  if pos.val = 0 then r0.flag0 else Nat.testBit r0.chalGate (pos.val - 1)

lemma concat4Bits_m1 {lenM lenR1 lenR0 : ℕ}
    (m1 m0 : Fin lenM → Bool) (r1 : Fin lenR1 → Bool) (r0 : Fin lenR0 → Bool) (w : Fin lenM) :
    concat4Bits m1 m0 r1 r0 ⟨w.val, by omega⟩ = m1 w := by
  simp [concat4Bits, w.isLt]

lemma concat4Bits_m0 {lenM lenR1 lenR0 : ℕ}
    (m1 m0 : Fin lenM → Bool) (r1 : Fin lenR1 → Bool) (r0 : Fin lenR0 → Bool) (w : Fin lenM) :
    concat4Bits m1 m0 r1 r0 ⟨lenM + w.val, by omega⟩ = m0 w := by
  have h1 : ¬ (lenM + w.val < lenM) := by omega
  have h2 : lenM + w.val < lenM + lenM := by omega
  simp only [concat4Bits, h1, h2, ↓reduceDIte]
  congr 1; ext; simp

lemma concat4Bits_r1 {lenM lenR1 lenR0 : ℕ}
    (m1 m0 : Fin lenM → Bool) (r1 : Fin lenR1 → Bool) (r0 : Fin lenR0 → Bool) (u : Fin lenR1) :
    concat4Bits m1 m0 r1 r0 ⟨2 * lenM + u.val, by omega⟩ = r1 u := by
  have h1 : ¬ (2 * lenM + u.val < lenM) := by omega
  have h2 : ¬ (2 * lenM + u.val < lenM + lenM) := by omega
  have h3 : 2 * lenM + u.val < lenM + lenM + lenR1 := by omega
  simp only [concat4Bits, h1, h2, h3, ↓reduceDIte]
  congr 1; ext; dsimp; omega

lemma concat4Bits_r0 {lenM lenR1 lenR0 : ℕ}
    (m1 m0 : Fin lenM → Bool) (r1 : Fin lenR1 → Bool) (r0 : Fin lenR0 → Bool) (u : Fin lenR0) :
    concat4Bits m1 m0 r1 r0 ⟨2 * lenM + lenR1 + u.val, by omega⟩ = r0 u := by
  have h1 : ¬ (2 * lenM + lenR1 + u.val < lenM) := by omega
  have h2 : ¬ (2 * lenM + lenR1 + u.val < lenM + lenM) := by omega
  have h3 : ¬ (2 * lenM + lenR1 + u.val < lenM + lenM + lenR1) := by omega
  simp only [concat4Bits, h1, h2, h3, ↓reduceDIte]
  congr 1; ext; dsimp; omega

lemma encodeFTDQCResp1_flag1 {s n k : ℕ} (r1 : FTDQCResp1 k) :
    encodeFTDQCResp1 s n k r1 ⟨0, by unfold ftdqcLenR1; omega⟩ = r1.flag1 := by
  simp [encodeFTDQCResp1]

lemma encodeFTDQCResp1_chal1 {s n k : ℕ} (r1 : FTDQCResp1 k) (b : ℕ) (hb : b < ftdqcBs s) :
    encodeFTDQCResp1 s n k r1 ⟨1 + b, by unfold ftdqcLenR1; omega⟩ = Nat.testBit r1.chalGate b := by
  have h1 : 1 + b ≠ 0 := by omega
  have h2 : 1 + b < 1 + ftdqcBs s := by omega
  simp only [encodeFTDQCResp1, h1, h2, ↓reduceIte]
  congr 1; omega

lemma encodeFTDQCResp1_coordBit {s n k : ℕ} (r1 : FTDQCResp1 k)
    (j : Fin (2 * k + 1)) (b : ℕ) (hb : b < ftdqcBn n) :
    encodeFTDQCResp1 s n k r1
      ⟨1 + ftdqcBs s + j.val * ftdqcBn n + b, by
        have h1 : (j.val + 1) * ftdqcBn n ≤ (2 * k + 1) * ftdqcBn n := Nat.mul_le_mul_right _ j.isLt
        have h2 : j.val * ftdqcBn n + ftdqcBn n = (j.val + 1) * ftdqcBn n := by ring
        unfold ftdqcLenR1; omega⟩ = Nat.testBit (r1.coords j) b := by
  set base := 1 + ftdqcBs s
  have hbn : 0 < ftdqcBn n := Nat.lt_of_le_of_lt (Nat.zero_le b) hb
  have h1 : base + j.val * ftdqcBn n + b ≠ 0 := by simp only [base]; omega
  have h2 : ¬ (base + j.val * ftdqcBn n + b < base) := by omega
  simp only [encodeFTDQCResp1]
  change (if base + j.val * ftdqcBn n + b = 0 then _
    else if base + j.val * ftdqcBn n + b < base then _
    else
      let rem := base + j.val * ftdqcBn n + b - base
      if hbn' : 0 < ftdqcBn n then
        if hj : rem / ftdqcBn n < 2 * k + 1 then
          Nat.testBit (r1.coords ⟨rem / ftdqcBn n, hj⟩) (rem % ftdqcBn n)
        else false
      else false) = Nat.testBit (r1.coords j) b
  simp only [h1, h2, hbn, ↓reduceDIte, ↓reduceIte]
  have hrem : base + j.val * ftdqcBn n + b - base = b + ftdqcBn n * j.val := by
    have : j.val * ftdqcBn n = ftdqcBn n * j.val := Nat.mul_comm _ _; omega
  rw [hrem, Nat.add_mul_div_left _ _ hbn, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hb,
    Nat.mod_eq_of_lt hb, zero_add]
  simp only [j.isLt, ↓reduceDIte]

lemma encodeFTDQCResp0_flag0 {s : ℕ} (r0 : FTDQCResp0) :
    encodeFTDQCResp0 s r0 ⟨0, by unfold ftdqcLenR0; omega⟩ = r0.flag0 := by
  simp [encodeFTDQCResp0]

lemma encodeFTDQCResp0_chal0 {s : ℕ} (r0 : FTDQCResp0) (b : ℕ) (hb : b < ftdqcBs s) :
    encodeFTDQCResp0 s r0 ⟨1 + b, by unfold ftdqcLenR0; omega⟩ = Nat.testBit r0.chalGate b := by
  simp [encodeFTDQCResp0]

/-- Gate-consistency verification gadget reading `bs + 3` transcript bits and `0` oracle queries. -/
def ftdqcCheckGate {n s k : ℕ} (C : FanIn2Circuit n s)
    (traceOff chalOff : ℕ) (htr : traceOff + (n + s) ≤ ftdqcLen n s k)
    (hch : chalOff + ftdqcBs s ≤ ftdqcLen n s k) (onCatch onFail : Bool) :
    BitQueryTree (ftdqcLen n s k) n :=
  readNatBits chalOff (ftdqcBs s) hch fun gNat =>
    if hg : gNat < s then
      let g : Fin s := ⟨gNat, hg⟩
      BitQueryTree.readBit ⟨traceOff + (n + g.val), by omega⟩
        (BitQueryTree.readBit ⟨traceOff + (C.leftWire g).val, by have := (C.leftWire g).isLt; omega⟩
          (BitQueryTree.readBit ⟨traceOff + (C.rightWire g).val, by have := (C.rightWire g).isLt; omega⟩
            (BitQueryTree.leaf (if C.gateOp g false false = false then onFail else onCatch))
            (BitQueryTree.leaf (if C.gateOp g false true = false then onFail else onCatch)))
          (BitQueryTree.readBit ⟨traceOff + (C.rightWire g).val, by have := (C.rightWire g).isLt; omega⟩
            (BitQueryTree.leaf (if C.gateOp g true false = false then onFail else onCatch))
            (BitQueryTree.leaf (if C.gateOp g true true = false then onFail else onCatch))))
        (BitQueryTree.readBit ⟨traceOff + (C.leftWire g).val, by have := (C.leftWire g).isLt; omega⟩
          (BitQueryTree.readBit ⟨traceOff + (C.rightWire g).val, by have := (C.rightWire g).isLt; omega⟩
            (BitQueryTree.leaf (if C.gateOp g false false = true then onFail else onCatch))
            (BitQueryTree.leaf (if C.gateOp g false true = true then onFail else onCatch)))
          (BitQueryTree.readBit ⟨traceOff + (C.rightWire g).val, by have := (C.rightWire g).isLt; omega⟩
            (BitQueryTree.leaf (if C.gateOp g true false = true then onFail else onCatch))
            (BitQueryTree.leaf (if C.gateOp g true true = true then onFail else onCatch))))
    else BitQueryTree.leaf onFail

lemma ftdqcCheckGate_oracleQueries {n s k : ℕ} (C : FanIn2Circuit n s)
    (traceOff chalOff : ℕ) (htr : traceOff + (n + s) ≤ ftdqcLen n s k)
    (hch : chalOff + ftdqcBs s ≤ ftdqcLen n s k) (onCatch onFail : Bool) :
    (ftdqcCheckGate C traceOff chalOff htr hch onCatch onFail).oracleQueries ≤ 0 := by
  unfold ftdqcCheckGate
  refine readNatBits_oracleQueries_le chalOff (ftdqcBs s) hch _ 0 fun gNat => ?_
  by_cases hg : gNat < s
  · simp [hg, BitQueryTree.readBit, BitQueryTree.leaf, BitQueryTree.oracleQueries]
  · simp [hg, BitQueryTree.leaf, BitQueryTree.oracleQueries]

lemma bitQueryTree_eval_readBit {L n : ℕ} (tr : Fin L → Bool) (x : BitVecN n) (S : Finset (Fin n))
    (pos : Fin L) (onF onT : BitQueryTree L n) :
    (BitQueryTree.readBit pos onF onT).eval tr x S =
      if tr pos then onT.eval tr x S else onF.eval tr x S := by
  cases h : tr pos <;> simp [BitQueryTree.readBit, BitQueryTree.eval, h]

lemma bitQueryTree_eval_queryOracle {L n : ℕ} (tr : Fin L → Bool) (x : BitVecN n) (S : Finset (Fin n))
    (i : Fin n) (onF onT : BitQueryTree L n) :
    (BitQueryTree.queryOracle i onF onT).eval tr x S =
      if xorSet x S i then onT.eval tr x S else onF.eval tr x S := by
  cases h : xorSet x S i <;> simp [BitQueryTree.queryOracle, BitQueryTree.eval, h]

lemma bitQueryTree_oracleQueriesOn_readBit {L n : ℕ} (tr : Fin L → Bool) (x : BitVecN n) (S : Finset (Fin n))
    (pos : Fin L) (onF onT : BitQueryTree L n) :
    (BitQueryTree.readBit pos onF onT).oracleQueriesOn tr x S =
      if tr pos then onT.oracleQueriesOn tr x S else onF.oracleQueriesOn tr x S := by
  cases h : tr pos <;> simp [BitQueryTree.readBit, BitQueryTree.oracleQueriesOn, h]

lemma ftdqcCheckGate_oracleQueriesOn {n s k : ℕ} (C : FanIn2Circuit n s)
    (traceOff chalOff : ℕ) (htr : traceOff + (n + s) ≤ ftdqcLen n s k)
    (hch : chalOff + ftdqcBs s ≤ ftdqcLen n s k) (onCatch onFail : Bool)
    (tr : Fin (ftdqcLen n s k) → Bool) (x : BitVecN n) (S : Finset (Fin n)) :
    (ftdqcCheckGate C traceOff chalOff htr hch onCatch onFail).oracleQueriesOn tr x S = 0 := by
  unfold ftdqcCheckGate
  rw [readNatBits_oracleQueriesOn]
  set gNat := decodeBits tr chalOff (ftdqcBs s) hch
  by_cases hg : gNat < s
  · simp only [hg, ↓reduceDIte, bitQueryTree_oracleQueriesOn_readBit]
    split_ifs <;> rfl
  · simp [hg, BitQueryTree.leaf, BitQueryTree.oracleQueriesOn]

lemma ftdqcCheckGate_transcriptQueries {n s k : ℕ} (C : FanIn2Circuit n s)
    (traceOff chalOff : ℕ) (htr : traceOff + (n + s) ≤ ftdqcLen n s k)
    (hch : chalOff + ftdqcBs s ≤ ftdqcLen n s k) (onCatch onFail : Bool) :
    (ftdqcCheckGate C traceOff chalOff htr hch onCatch onFail).transcriptQueries ≤ ftdqcBs s + 3 := by
  unfold ftdqcCheckGate
  refine readNatBits_transcriptQueries_le chalOff (ftdqcBs s) hch _ 3 fun gNat => ?_
  by_cases hg : gNat < s
  · simp [hg, BitQueryTree.readBit, BitQueryTree.leaf, BitQueryTree.transcriptQueries]
  · simp [hg, BitQueryTree.leaf, BitQueryTree.transcriptQueries]

lemma ftdqcCheckGate_eval {n s k : ℕ} (C : FanIn2Circuit n s)
    (traceOff chalOff : ℕ) (htr : traceOff + (n + s) ≤ ftdqcLen n s k)
    (hch : chalOff + ftdqcBs s ≤ ftdqcLen n s k) (onCatch onFail : Bool)
    (tr : Fin (ftdqcLen n s k) → Bool) (T : Fin (n + s) → Bool)
    (hT : ∀ w : Fin (n + s), tr ⟨traceOff + w.val, by omega⟩ = T w)
    (x : BitVecN n) (S : Finset (Fin n)) :
    let gNat := decodeBits tr chalOff (ftdqcBs s) hch
    (ftdqcCheckGate C traceOff chalOff htr hch onCatch onFail).eval tr x S =
      if hg : gNat < s then
        let g : Fin s := ⟨gNat, hg⟩
        if T ⟨n + g.val, Nat.add_lt_add_left g.isLt n⟩ = C.gateOp g (T (C.leftWire g)) (T (C.rightWire g))
        then onFail else onCatch
      else onFail := by
  dsimp only
  unfold ftdqcCheckGate
  rw [readNatBits_eval]
  set gNat := decodeBits tr chalOff (ftdqcBs s) hch
  by_cases hg : gNat < s
  · simp only [hg, ↓reduceDIte, bitQueryTree_eval_readBit]
    let g : Fin s := ⟨gNat, hg⟩
    have hw0 := hT ⟨n + g.val, Nat.add_lt_add_left g.isLt n⟩
    have hwL := hT (C.leftWire g)
    have hwR := hT (C.rightWire g)
    rw [hw0, hwL, hwR]
    cases T ⟨n + g.val, Nat.add_lt_add_left g.isLt n⟩ <;>
    cases T (C.leftWire g) <;>
    cases T (C.rightWire g) <;>
    cases C.gateOp g _ _ <;>
    simp [BitQueryTree.leaf, BitQueryTree.eval]
  · simp [hg, BitQueryTree.leaf, BitQueryTree.eval]

/-- Input-disagreement majority loop over `2k + 1` distinct input coordinates. -/
def ftdqcMajorityLoop {n s : ℕ} (k : ℕ) :
    (rem : ℕ) → (j : ℕ) → (j + rem = 2 * k + 1) → Finset (Fin n) → ℕ →
    BitQueryTree (ftdqcLen n s k) n
  | 0, _, _, _, votes1 => BitQueryTree.leaf (decide (k + 1 ≤ votes1))
  | rem + 1, j, hsum, seen, votes1 =>
    let bs := ftdqcBs s
    let bn := ftdqcBn n
    let off := 2 * (n + s) + 1 + bs + j * bn
    readNatBits off bn (by
      have h1 : (j + 1) * ftdqcBn n ≤ (2 * k + 1) * ftdqcBn n := Nat.mul_le_mul_right _ (by omega)
      have h2 : j * ftdqcBn n + ftdqcBn n = (j + 1) * ftdqcBn n := by ring
      dsimp only [bs, bn, off, ftdqcLen, ftdqcLenR1, ftdqcLenR0]; omega) fun idx =>
      if hidx : idx < n then
        let i : Fin n := ⟨idx, hidx⟩
        if i ∈ seen then BitQueryTree.leaf false
        else
          BitQueryTree.readBit ⟨i.val, by unfold ftdqcLen; omega⟩
            (BitQueryTree.readBit ⟨(n + s) + i.val, by unfold ftdqcLen; omega⟩
              (BitQueryTree.leaf false)
              (BitQueryTree.queryOracle i
                (ftdqcMajorityLoop k rem (j + 1) (by omega) (insert i seen) (votes1 + 1))
                (ftdqcMajorityLoop k rem (j + 1) (by omega) (insert i seen) votes1)))
            (BitQueryTree.readBit ⟨(n + s) + i.val, by unfold ftdqcLen; omega⟩
              (BitQueryTree.queryOracle i
                (ftdqcMajorityLoop k rem (j + 1) (by omega) (insert i seen) votes1)
                (ftdqcMajorityLoop k rem (j + 1) (by omega) (insert i seen) (votes1 + 1)))
              (BitQueryTree.leaf false))
      else BitQueryTree.leaf false

lemma ftdqcMajorityLoop_oracleQueries {n s : ℕ} (k : ℕ) :
    ∀ (rem j : ℕ) (hsum : j + rem = 2 * k + 1) (seen : Finset (Fin n)) (votes1 : ℕ),
      (ftdqcMajorityLoop (n := n) (s := s) k rem j hsum seen votes1).oracleQueries ≤ rem := by
  intro rem
  induction rem with
  | zero => intro j hsum seen votes1; simp [ftdqcMajorityLoop, BitQueryTree.leaf, BitQueryTree.oracleQueries]
  | succ rem' ih =>
    intro j hsum seen votes1
    unfold ftdqcMajorityLoop
    refine readNatBits_oracleQueries_le _ _ _ _ (rem' + 1) fun idx => ?_
    by_cases hidx : idx < n
    · simp only [hidx, ↓reduceDIte]
      by_cases hmem : (⟨idx, hidx⟩ : Fin n) ∈ seen
      · simp [hmem, BitQueryTree.leaf, BitQueryTree.oracleQueries]
      · simp only [hmem, ↓reduceIte, BitQueryTree.readBit, BitQueryTree.queryOracle,
          BitQueryTree.leaf, BitQueryTree.oracleQueries, Bool.cond_false, Bool.cond_true]
        have h1 := ih (j + 1) (by omega) (insert ⟨idx, hidx⟩ seen) (votes1 + 1)
        have h2 := ih (j + 1) (by omega) (insert ⟨idx, hidx⟩ seen) votes1
        omega
    · simp [hidx, BitQueryTree.leaf, BitQueryTree.oracleQueries]

lemma ftdqcMajorityLoop_transcriptQueries {n s : ℕ} (k : ℕ) :
    ∀ (rem j : ℕ) (hsum : j + rem = 2 * k + 1) (seen : Finset (Fin n)) (votes1 : ℕ),
      (ftdqcMajorityLoop (n := n) (s := s) k rem j hsum seen votes1).transcriptQueries ≤
        rem * (ftdqcBn n + 2) := by
  intro rem
  induction rem with
  | zero => intro j hsum seen votes1; simp [ftdqcMajorityLoop, BitQueryTree.leaf, BitQueryTree.transcriptQueries]
  | succ rem' ih =>
    intro j hsum seen votes1
    unfold ftdqcMajorityLoop
    have hmul : (rem' + 1) * (ftdqcBn n + 2) = ftdqcBn n + (2 + rem' * (ftdqcBn n + 2)) := by ring
    rw [hmul]
    refine readNatBits_transcriptQueries_le _ _ _ _ (2 + rem' * (ftdqcBn n + 2)) fun idx => ?_
    by_cases hidx : idx < n
    · simp only [hidx, ↓reduceDIte]
      by_cases hmem : (⟨idx, hidx⟩ : Fin n) ∈ seen
      · simp [hmem, BitQueryTree.leaf, BitQueryTree.transcriptQueries]
      · simp only [hmem, ↓reduceIte, BitQueryTree.readBit, BitQueryTree.queryOracle,
          BitQueryTree.leaf, BitQueryTree.transcriptQueries, Bool.cond_false, Bool.cond_true]
        have h1 := ih (j + 1) (by omega) (insert ⟨idx, hidx⟩ seen) (votes1 + 1)
        have h2 := ih (j + 1) (by omega) (insert ⟨idx, hidx⟩ seen) votes1
        omega
    · simp [hidx, BitQueryTree.leaf, BitQueryTree.transcriptQueries]

lemma ftdqcMajorityLoop_complete {n s k : ℕ} (C : FanIn2Circuit n s)
    (m0 : Fin (n + s) → Bool) (r1 : FTDQCResp1 k) (r0Bits : Fin (ftdqcLenR0 s) → Bool)
    (x : BitVecN n) (S : Finset (Fin n)) (hSk : S.card ≤ k)
    (coords : Fin (2 * k + 1) → Fin n) (hinj : Function.Injective coords)
    (hrc : ∀ t : Fin (2 * k + 1), r1.coords t = (coords t).val)
    (hdis : ∀ t : Fin (2 * k + 1),
      x (coords t) ≠ m0 ⟨(coords t).val, Nat.lt_of_lt_of_le (coords t).isLt (Nat.le_add_right n s)⟩) :
    ∀ (rem j : ℕ) (hsum : j + rem = 2 * k + 1) (seen : Finset (Fin n)) (votes1 : ℕ),
      (∀ t : Fin (2 * k + 1), j ≤ t.val → coords t ∉ seen) →
      seen.card = j →
      seen.card ≤ votes1 + (seen ∩ S).card →
      (ftdqcMajorityLoop (n := n) (s := s) k rem j hsum seen votes1).eval
        (concat4Bits (evalCircuitTrace C x) m0 (encodeFTDQCResp1 s n k r1) r0Bits) x S = true := by
  intro rem
  induction rem with
  | zero =>
    intro j hsum seen votes1 _ hcard hinv
    simp only [ftdqcMajorityLoop, BitQueryTree.leaf, BitQueryTree.eval, decide_eq_true_eq]
    have hle : (seen ∩ S).card ≤ k := le_trans (Finset.card_le_card Finset.inter_subset_right) hSk
    omega
  | succ rem' ih =>
    intro j hsum seen votes1 hnot hcard hinv
    unfold ftdqcMajorityLoop
    rw [readNatBits_eval]
    let t : Fin (2 * k + 1) := ⟨j, by omega⟩
    let i : Fin n := coords t
    have hbound : 2 * (n + s) + 1 + ftdqcBs s + j * ftdqcBn n + ftdqcBn n ≤ ftdqcLen n s k := by
      have h1 : (j + 1) * ftdqcBn n ≤ (2 * k + 1) * ftdqcBn n := Nat.mul_le_mul_right _ (by omega)
      have h2 : j * ftdqcBn n + ftdqcBn n = (j + 1) * ftdqcBn n := by ring
      unfold ftdqcLen ftdqcLenR1 ftdqcLenR0; omega
    have hdec : decodeBits (concat4Bits (evalCircuitTrace C x) m0 (encodeFTDQCResp1 s n k r1) r0Bits)
        (2 * (n + s) + 1 + ftdqcBs s + j * ftdqcBn n) (ftdqcBn n) hbound = i.val := by
      refine decodeBits_of_lt_pow _ _ i.val (ftdqcBn n) hbound
        (Nat.lt_of_lt_of_le i.isLt (Nat.le_pow_clog (by norm_num) n)) ?_
      intro b hb
      have hsub : 1 + ftdqcBs s + j * ftdqcBn n + b < ftdqcLenR1 s n k := by
        have h1 : (j + 1) * ftdqcBn n ≤ (2 * k + 1) * ftdqcBn n := Nat.mul_le_mul_right _ (by omega)
        have h2 : j * ftdqcBn n + ftdqcBn n = (j + 1) * ftdqcBn n := by ring
        unfold ftdqcLenR1; omega
      have hcat := concat4Bits_r1 (evalCircuitTrace C x) m0 (encodeFTDQCResp1 s n k r1) r0Bits
        ⟨1 + ftdqcBs s + j * ftdqcBn n + b, hsub⟩
      have hidxEq : (⟨2 * (n + s) + 1 + ftdqcBs s + j * ftdqcBn n + b, by omega⟩ : Fin (ftdqcLen n s k)) =
          ⟨2 * (n + s) + (1 + ftdqcBs s + j * ftdqcBn n + b), by omega⟩ := by ext; dsimp; omega
      rw [hidxEq, hcat]
      have h := encodeFTDQCResp1_coordBit (s := s) (n := n) r1 t b hb
      rw [hrc t] at h; exact h
    rw [hdec]
    have hi_not : i ∉ seen := hnot t le_rfl
    simp only [i.isLt, hi_not, ↓reduceDIte, ↓reduceIte, bitQueryTree_eval_readBit]
    have hm1i : concat4Bits (evalCircuitTrace C x) m0 (encodeFTDQCResp1 s n k r1) r0Bits
        ⟨i.val, by unfold ftdqcLenR1 ftdqcLenR0; omega⟩ = x i := by
      have h1 := concat4Bits_m1 (evalCircuitTrace C x) m0 (encodeFTDQCResp1 s n k r1) r0Bits
        ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n s)⟩
      rw [evalCircuitTrace_input] at h1; exact h1
    have hm0i : concat4Bits (evalCircuitTrace C x) m0 (encodeFTDQCResp1 s n k r1) r0Bits
        ⟨(n + s) + i.val, by unfold ftdqcLenR1 ftdqcLenR0; omega⟩ =
        m0 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n s)⟩ :=
      concat4Bits_m0 (evalCircuitTrace C x) m0 (encodeFTDQCResp1 s n k r1) r0Bits
        ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n s)⟩
    rw [hm1i, hm0i]
    have hne : x i ≠ m0 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n s)⟩ := hdis t
    have hnot' : ∀ t' : Fin (2 * k + 1), j + 1 ≤ t'.val → coords t' ∉ insert i seen := by
      intro t' ht' hmem
      rcases Finset.mem_insert.mp hmem with heq | hmemS
      · have : t' = t := hinj heq
        have : t'.val = j := congrArg Fin.val this
        omega
      · exact hnot t' (by omega) hmemS
    have hcard' : (insert i seen).card = j + 1 := by rw [Finset.card_insert_of_notMem hi_not, hcard]
    have hinter_in : i ∈ S → ((insert i seen) ∩ S).card = (seen ∩ S).card + 1 := fun hiS => by
      have h1 : (insert i seen) ∩ S = insert i (seen ∩ S) := by
        ext u; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hu, huS⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hu, huS⟩
        · rintro (rfl | ⟨hu, huS⟩)
          · exact ⟨Or.inl rfl, hiS⟩
          · exact ⟨Or.inr hu, huS⟩
      have hni : i ∉ seen ∩ S := fun h => hi_not (Finset.mem_inter.mp h).1
      rw [h1, Finset.card_insert_of_notMem hni]
    have hinter_out : i ∉ S → ((insert i seen) ∩ S).card = (seen ∩ S).card := fun hiS => by
      have h1 : (insert i seen) ∩ S = seen ∩ S := by
        ext u; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hu, huS⟩
          · exact False.elim (hiS huS)
          · exact ⟨hu, huS⟩
        · rintro ⟨hu, huS⟩; exact ⟨Or.inr hu, huS⟩
      rw [h1]
    cases hx : x i <;>
    cases hm0 : m0 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n s)⟩
    · exact False.elim (hne (by rw [hx, hm0]))
    · simp only [Bool.false_eq_true, ↓reduceIte, bitQueryTree_eval_queryOracle]
      by_cases hiS : i ∈ S
      · have hxo : xorSet x S i = true := by unfold xorSet; simp [hiS, hx]
        simp only [hxo, ↓reduceIte]
        exact ih (j + 1) (by omega) (insert i seen) votes1 hnot' hcard' (by rw [hcard', hinter_in hiS]; omega)
      · have hxo : xorSet x S i = false := by unfold xorSet; simp [hiS, hx]
        simp only [hxo, Bool.false_eq_true, ↓reduceIte]
        exact ih (j + 1) (by omega) (insert i seen) (votes1 + 1) hnot' hcard' (by rw [hcard', hinter_out hiS]; omega)
    · simp only [Bool.false_eq_true, ↓reduceIte, bitQueryTree_eval_queryOracle]
      by_cases hiS : i ∈ S
      · have hxo : xorSet x S i = false := by unfold xorSet; simp [hiS, hx]
        simp only [hxo, Bool.false_eq_true, ↓reduceIte]
        exact ih (j + 1) (by omega) (insert i seen) votes1 hnot' hcard' (by rw [hcard', hinter_in hiS]; omega)
      · have hxo : xorSet x S i = true := by unfold xorSet; simp [hiS, hx]
        simp only [hxo, ↓reduceIte]
        exact ih (j + 1) (by omega) (insert i seen) (votes1 + 1) hnot' hcard' (by rw [hcard', hinter_out hiS]; omega)
    · exact False.elim (hne (by rw [hx, hm0]))

lemma ftdqcMajorityLoop_sound {n s k : ℕ} (C : FanIn2Circuit n s)
    (m1 : Fin (n + s) → Bool) (r1Bits : Fin (ftdqcLenR1 s n k) → Bool) (r0Bits : Fin (ftdqcLenR0 s) → Bool)
    (x : BitVecN n) (S : Finset (Fin n)) (hSk : S.card ≤ k) :
    ∀ (rem j : ℕ) (hsum : j + rem = 2 * k + 1) (seen : Finset (Fin n)) (votes1 : ℕ),
      votes1 ≤ (seen ∩ S).card →
      (ftdqcMajorityLoop (n := n) (s := s) k rem j hsum seen votes1).eval
        (concat4Bits m1 (evalCircuitTrace C x) r1Bits r0Bits) x S = false := by
  intro rem
  induction rem with
  | zero =>
    intro j hsum seen votes1 hinv
    simp only [ftdqcMajorityLoop, BitQueryTree.leaf, BitQueryTree.eval, decide_eq_false_iff_not]
    have hle : (seen ∩ S).card ≤ k := le_trans (Finset.card_le_card Finset.inter_subset_right) hSk
    omega
  | succ rem' ih =>
    intro j hsum seen votes1 hinv
    unfold ftdqcMajorityLoop
    rw [readNatBits_eval]
    set idx := decodeBits (concat4Bits m1 (evalCircuitTrace C x) r1Bits r0Bits)
      (2 * (n + s) + 1 + ftdqcBs s + j * ftdqcBn n) (ftdqcBn n) _
    by_cases hidx : idx < n
    · simp only [hidx, ↓reduceDIte]
      by_cases hiS_seen : (⟨idx, hidx⟩ : Fin n) ∈ seen
      · simp [hiS_seen, BitQueryTree.leaf, BitQueryTree.eval]
      · simp only [hiS_seen, ↓reduceIte, bitQueryTree_eval_readBit]
        let i : Fin n := ⟨idx, hidx⟩
        have hm1i : concat4Bits m1 (evalCircuitTrace C x) r1Bits r0Bits
            ⟨i.val, by unfold ftdqcLenR1 ftdqcLenR0; omega⟩ =
            m1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n s)⟩ :=
          concat4Bits_m1 m1 (evalCircuitTrace C x) r1Bits r0Bits
            ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n s)⟩
        have hm0i : concat4Bits m1 (evalCircuitTrace C x) r1Bits r0Bits
            ⟨(n + s) + i.val, by unfold ftdqcLenR1 ftdqcLenR0; omega⟩ = x i := by
          have h0 := concat4Bits_m0 m1 (evalCircuitTrace C x) r1Bits r0Bits
            ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n s)⟩
          rw [evalCircuitTrace_input] at h0; exact h0
        rw [hm1i, hm0i]
        have hinter_in : i ∈ S → ((insert i seen) ∩ S).card = (seen ∩ S).card + 1 := fun hiS => by
          have h1 : (insert i seen) ∩ S = insert i (seen ∩ S) := by
            ext u; simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hu, huS⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hu, huS⟩
            · rintro (rfl | ⟨hu, huS⟩)
              · exact ⟨Or.inl rfl, hiS⟩
              · exact ⟨Or.inr hu, huS⟩
          have hni : i ∉ seen ∩ S := fun h => hiS_seen (Finset.mem_inter.mp h).1
          rw [h1, Finset.card_insert_of_notMem hni]
        have hinter_out : i ∉ S → ((insert i seen) ∩ S).card = (seen ∩ S).card := fun hiS => by
          have h1 : (insert i seen) ∩ S = seen ∩ S := by
            ext u; simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hu, huS⟩
              · exact False.elim (hiS huS)
              · exact ⟨hu, huS⟩
            · rintro ⟨hu, huS⟩; exact ⟨Or.inr hu, huS⟩
          rw [h1]
        cases hm1 : m1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n s)⟩ <;>
        cases hx : x i
        · simp [BitQueryTree.leaf, BitQueryTree.eval]
        · simp only [Bool.false_eq_true, ↓reduceIte, bitQueryTree_eval_queryOracle]
          by_cases hiS : i ∈ S
          · have hxo : xorSet x S ⟨idx, hidx⟩ = false := by unfold xorSet; simp [i] at hiS hx; simp [hiS, hx]
            simp only [hxo, Bool.false_eq_true, ↓reduceIte]
            exact ih (j + 1) (by omega) (insert i seen) (votes1 + 1) (by rw [hinter_in hiS]; omega)
          · have hxo : xorSet x S ⟨idx, hidx⟩ = true := by unfold xorSet; simp [i] at hiS hx; simp [hiS, hx]
            simp only [hxo, ↓reduceIte]
            exact ih (j + 1) (by omega) (insert i seen) votes1 (by rw [hinter_out hiS]; omega)
        · simp only [Bool.false_eq_true, ↓reduceIte, bitQueryTree_eval_queryOracle]
          by_cases hiS : i ∈ S
          · have hxo : xorSet x S ⟨idx, hidx⟩ = true := by unfold xorSet; simp [i] at hiS hx; simp [hiS, hx]
            simp only [hxo, ↓reduceIte]
            exact ih (j + 1) (by omega) (insert i seen) (votes1 + 1) (by rw [hinter_in hiS]; omega)
          · have hxo : xorSet x S ⟨idx, hidx⟩ = false := by unfold xorSet; simp [i] at hiS hx; simp [hiS, hx]
            simp only [hxo, Bool.false_eq_true, ↓reduceIte]
            exact ih (j + 1) (by omega) (insert i seen) votes1 (by rw [hinter_out hiS]; omega)
        · simp [BitQueryTree.leaf, BitQueryTree.eval]
    · simp [hidx, BitQueryTree.leaf, BitQueryTree.eval]

/-- Complete 2-round deterministic `FT-DQC` verifier tree: both gate challenges execute first
    (`0` oracle queries), followed by `(2k + 1)`-coordinate input-disagreement majority. -/
def ftdqcVerifier {n s : ℕ} (C : FanIn2Circuit n s) (k : ℕ) :
    BitQueryTree (ftdqcLen n s k) n :=
  BitQueryTree.readBit ⟨C.outWire.val, by have := C.outWire.isLt; unfold ftdqcLen ftdqcLenR1 ftdqcLenR0; omega⟩
    (BitQueryTree.leaf false)
    (BitQueryTree.readBit ⟨(n + s) + C.outWire.val, by have := C.outWire.isLt; unfold ftdqcLen ftdqcLenR1 ftdqcLenR0; omega⟩
      (BitQueryTree.readBit ⟨2 * (n + s), by unfold ftdqcLen ftdqcLenR1 ftdqcLenR0; omega⟩
        (BitQueryTree.readBit ⟨2 * (n + s) + ftdqcLenR1 s n k, by unfold ftdqcLen ftdqcLenR1 ftdqcLenR0; omega⟩
          (ftdqcMajorityLoop k (2 * k + 1) 0 (by omega) ∅ 0)
          (ftdqcCheckGate C 0 (2 * (n + s) + ftdqcLenR1 s n k + 1)
            (by unfold ftdqcLen ftdqcLenR1 ftdqcLenR0; omega) (by unfold ftdqcLen ftdqcLenR1 ftdqcLenR0; omega) false true))
        (ftdqcCheckGate C (n + s) (2 * (n + s) + 1)
          (by unfold ftdqcLen ftdqcLenR1 ftdqcLenR0; omega) (by unfold ftdqcLen ftdqcLenR1 ftdqcLenR0; omega) true false))
      (BitQueryTree.leaf true))

/-- Honest Prover 1 Round-2 strategy: challenge an inconsistent gate of `m0` if one exists,
    otherwise output `2k + 1` distinct disagreement input indices. -/
noncomputable def ftdqcHonestR2P1 {n s : ℕ} (C : FanIn2Circuit n s) (k : ℕ)
    (x : BitVecN n) (m0 : Fin (n + s) → Bool) : FTDQCResp1 k := by
  classical
  exact if hbad : ¬ TraceGateConsistent C m0 then
    let g : Fin s := Classical.choose (not_forall.mp hbad)
    { flag1 := true, chalGate := g.val, coords := fun _ => 0 }
  else
    let D : Finset (Fin n) := disagreeSet x (fun i : Fin n =>
      m0 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n s)⟩)
    if hD : 2 * k + 1 ≤ D.card then
      let T : Finset (Fin n) := Classical.choose (Finset.exists_subset_card_eq hD)
      have hTc : T.card = 2 * k + 1 := (Classical.choose_spec (Finset.exists_subset_card_eq hD)).2
      { flag1 := false
        chalGate := 0
        coords := fun t => (T.equivFin.symm (Fin.cast hTc.symm t)).1.val }
    else
      { flag1 := false, chalGate := 0, coords := fun _ => 0 }

/-- Honest Prover 0 Round-2 strategy: challenge an inconsistent gate of `m1` if one exists. -/
noncomputable def ftdqcHonestR2P0 {n s : ℕ} (C : FanIn2Circuit n s)
    (_x : BitVecN n) (m1 : Fin (n + s) → Bool) : FTDQCResp0 := by
  classical
  exact if hbad : ¬ TraceGateConsistent C m1 then
    let g : Fin s := Classical.choose (not_forall.mp hbad)
    { flag0 := true, chalGate := g.val }
  else
    { flag0 := false, chalGate := 0 }

/-- Canonical 2-round deterministic `FT-DQC` protocol with fixed raw bitstring concatenation `concat4Bits`. -/
noncomputable def ftdqcProt {n s : ℕ} (C : FanIn2Circuit n s) (k : ℕ) :
    FTDQCProtocol n (n + s) (ftdqcLenR1 s n k) (ftdqcLenR0 s) where
  verifier := ftdqcVerifier C k
  honestR1P1 := evalCircuitTrace C
  honestR1P0 := evalCircuitTrace C
  honestR2P1 := fun x m0 => encodeFTDQCResp1 s n k (ftdqcHonestR2P1 C k x m0)
  honestR2P0 := fun x m1 => encodeFTDQCResp0 s (ftdqcHonestR2P0 C x m1)

/-- **2-Round Deterministic 0-Error `FT-DQC` Upper Bound (`MainTheorem3Spec (3b-1)`).** -/
theorem ftdqc_circuit_upper_bound {n s k : ℕ} (C : FanIn2Circuit n s) (P : PromisePair n)
    (_hP : P.Valid) (hA : C.Acyclic) (hrob : CircuitRobust C P (2 * k + 1)) :
    ∃ (lenR1 lenR0 : ℕ) (prot : FTDQCProtocol n (n + s) lenR1 lenR0),
      prot.verifier.oracleQueries ≤ 2 * k + 1 ∧
      prot.verifier.transcriptQueries ≤
        2 * (Nat.clog 2 s + 5) + (2 * k + 1) * (Nat.clog 2 n + 2) ∧
      (∀ x ∈ P.D1, ∀ (m0 : Fin (n + s) → Bool) (r0 : Fin lenR0 → Bool) (S : Finset (Fin n)), S.card ≤ k →
        let tr := concat4Bits (prot.honestR1P1 x) m0 (prot.honestR2P1 x m0) r0
        prot.verifier.eval tr x S = true ∧
        (¬ TraceGateConsistent C m0 → prot.verifier.oracleQueriesOn tr x S = 0)) ∧
      (∀ x ∈ P.D0, ∀ (m1 : Fin (n + s) → Bool) (r1 : Fin lenR1 → Bool) (S : Finset (Fin n)), S.card ≤ k →
        let tr := concat4Bits m1 (prot.honestR1P0 x) r1 (prot.honestR2P0 x m1)
        prot.verifier.eval tr x S = false ∧
        (¬ TraceGateConsistent C m1 → prot.verifier.oracleQueriesOn tr x S = 0)) := by
  refine ⟨ftdqcLenR1 s n k, ftdqcLenR0 s, ftdqcProt C k, ?_, ?_, ?_, ?_⟩
  · -- Oracle query budget ≤ 2k + 1
    dsimp only [ftdqcProt, ftdqcVerifier]
    simp only [BitQueryTree.readBit, BitQueryTree.leaf, BitQueryTree.oracleQueries,
      Bool.cond_false, Bool.cond_true]
    have h1 := ftdqcCheckGate_oracleQueries (k := k) C (n + s) (2 * (n + s) + 1)
      (by unfold ftdqcLen ftdqcLenR1 ftdqcLenR0; omega) (by unfold ftdqcLen ftdqcLenR1 ftdqcLenR0; omega) true false
    have h2 := ftdqcCheckGate_oracleQueries (k := k) C 0 (2 * (n + s) + ftdqcLenR1 s n k + 1)
      (by unfold ftdqcLen ftdqcLenR1 ftdqcLenR0; omega) (by unfold ftdqcLen ftdqcLenR1 ftdqcLenR0; omega) false true
    have h3 := ftdqcMajorityLoop_oracleQueries (n := n) (s := s) k (2 * k + 1) 0 (by omega) ∅ 0
    omega
  · -- Transcript bit-query budget ≤ 2 * (clog 2 s + 5) + (2k + 1) * (clog 2 n + 2)
    dsimp only [ftdqcProt, ftdqcVerifier]
    simp only [BitQueryTree.readBit, BitQueryTree.leaf, BitQueryTree.transcriptQueries,
      Bool.cond_false, Bool.cond_true]
    have h1 := ftdqcCheckGate_transcriptQueries (k := k) C (n + s) (2 * (n + s) + 1)
      (by unfold ftdqcLen ftdqcLenR1 ftdqcLenR0; omega) (by unfold ftdqcLen ftdqcLenR1 ftdqcLenR0; omega) true false
    have h2 := ftdqcCheckGate_transcriptQueries (k := k) C 0 (2 * (n + s) + ftdqcLenR1 s n k + 1)
      (by unfold ftdqcLen ftdqcLenR1 ftdqcLenR0; omega) (by unfold ftdqcLen ftdqcLenR1 ftdqcLenR0; omega) false true
    have h3 := ftdqcMajorityLoop_transcriptQueries (n := n) (s := s) k (2 * k + 1) 0 (by omega) ∅ 0
    unfold ftdqcBs at h1 h2
    unfold ftdqcBn at h3
    omega
  · -- Completeness + 0-oracle on gate-inconsistent `m0`
    intro x hx m0 r0 S hSk
    dsimp only [ftdqcProt, ftdqcVerifier]
    set m1 := evalCircuitTrace C x
    set r1 := ftdqcHonestR2P1 C k x m0
    set r1Bits := encodeFTDQCResp1 s n k r1
    set tr := concat4Bits m1 m0 r1Bits r0
    have hm1_out : tr ⟨C.outWire.val, by have := C.outWire.isLt; unfold ftdqcLenR1 ftdqcLenR0; omega⟩ = true := by
      dsimp only [tr]; rw [concat4Bits_m1 m1 m0 r1Bits r0 C.outWire]
      exact evalCircuit_D1_eq_true C P hrob hx
    have hm0_out : tr ⟨(n + s) + C.outWire.val, by have := C.outWire.isLt; unfold ftdqcLenR1 ftdqcLenR0; omega⟩ =
        m0 C.outWire := concat4Bits_m0 m1 m0 r1Bits r0 C.outWire
    have hfl1 : tr ⟨2 * (n + s), by unfold ftdqcLenR1 ftdqcLenR0; omega⟩ = r1.flag1 := by
      have h := concat4Bits_r1 m1 m0 r1Bits r0 ⟨0, by unfold ftdqcLenR1; omega⟩
      rw [← encodeFTDQCResp1_flag1 (s := s) (n := n) r1]
      simpa [tr, r1Bits] using h
    have hfl0 : tr ⟨2 * (n + s) + ftdqcLenR1 s n k, by unfold ftdqcLenR1 ftdqcLenR0; omega⟩ =
        r0 ⟨0, by unfold ftdqcLenR0; omega⟩ := by
      have h := concat4Bits_r0 m1 m0 r1Bits r0 ⟨0, by unfold ftdqcLenR0; omega⟩
      simpa [tr] using h
    simp only [bitQueryTree_eval_readBit, bitQueryTree_oracleQueriesOn_readBit,
      hm1_out, hm0_out, hfl1, hfl0, ↓reduceIte]
    cases hm0o : m0 C.outWire
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hbad : ¬ TraceGateConsistent C m0
      · have hr1_flag : r1.flag1 = true := by simp [r1, ftdqcHonestR2P1, hbad]
        have hr1_g : r1.chalGate = (Classical.choose (not_forall.mp hbad)).val := by
          simp [r1, ftdqcHonestR2P1, hbad]
        set g : Fin s := Classical.choose (not_forall.mp hbad)
        have hg_bad : m0 ⟨n + g.val, Nat.add_lt_add_left g.isLt n⟩ ≠
            C.gateOp g (m0 (C.leftWire g)) (m0 (C.rightWire g)) :=
          Classical.choose_spec (not_forall.mp hbad)
        simp only [hr1_flag, ↓reduceIte]
        constructor
        · rw [ftdqcCheckGate_eval C (n + s) (2 * (n + s) + 1) _ _ true false tr m0
            (fun w => concat4Bits_m0 m1 m0 r1Bits r0 w) x S]
          have hdec : decodeBits tr (2 * (n + s) + 1) (ftdqcBs s)
              (by unfold ftdqcLenR1 ftdqcLenR0; omega) = g.val := by
            refine decodeBits_of_lt_pow tr (2 * (n + s) + 1) g.val (ftdqcBs s) _
              (Nat.lt_of_lt_of_le g.isLt (Nat.le_pow_clog (by norm_num) s)) ?_
            intro b hb
            have hcat := concat4Bits_r1 m1 m0 r1Bits r0 ⟨1 + b, by unfold ftdqcLenR1; omega⟩
            have hidxEq : (⟨2 * (n + s) + 1 + b, by unfold ftdqcLen ftdqcLenR1 ftdqcLenR0; omega⟩ :
                Fin (ftdqcLen n s k)) = ⟨2 * (n + s) + (1 + b), by unfold ftdqcLen ftdqcLenR1 ftdqcLenR0; omega⟩ := by
              ext; dsimp; omega
            rw [← hr1_g]; dsimp only [tr]; rw [hidxEq, hcat]
            exact encodeFTDQCResp1_chal1 r1 b hb
          rw [hdec]; simp only [g.isLt, ↓reduceDIte]
          have hne : ¬ (m0 ⟨n + g.val, Nat.add_lt_add_left g.isLt n⟩ =
              C.gateOp g (m0 (C.leftWire g)) (m0 (C.rightWire g))) := hg_bad
          simp [hne]
        · intro _
          exact ftdqcCheckGate_oracleQueriesOn C (n + s) (2 * (n + s) + 1) _ _ true false tr x S
      · have hcon0 : TraceGateConsistent C m0 := not_not.mp hbad
        let z0 : BitVecN n := fun i => m0 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n s)⟩
        have hm0_eq : m0 = evalCircuitTrace C z0 := trace_eq_evalCircuitTrace_of_gateConsistent C hA m0 hcon0
        have hev0 : evalCircuit C z0 = false := by unfold evalCircuit; rw [← hm0_eq, hm0o]
        have hDcard : 2 * k + 1 ≤ (disagreeSet x z0).card := hrob.1 x hx z0 hev0
        have hr1_flag : r1.flag1 = false := by simp [r1, ftdqcHonestR2P1, hbad, hDcard, z0]
        simp only [hr1_flag, Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, fun h => False.elim (h hcon0)⟩
        cases hf0 : r0 ⟨0, by unfold ftdqcLenR0; omega⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]
          let T : Finset (Fin n) := Classical.choose (Finset.exists_subset_card_eq hDcard)
          have hTspec := Classical.choose_spec (Finset.exists_subset_card_eq hDcard)
          have hTsub : T ⊆ disagreeSet x z0 := hTspec.1
          have hTc : T.card = 2 * k + 1 := hTspec.2
          let coords : Fin (2 * k + 1) → Fin n := fun t => (T.equivFin.symm (Fin.cast hTc.symm t)).1
          have hinj : Function.Injective coords := fun t1 t2 heq => by
            have h1 := T.equivFin.symm.injective (Subtype.ext heq)
            exact Fin.cast_injective hTc.symm h1
          have hrc : ∀ t : Fin (2 * k + 1), r1.coords t = (coords t).val := by
            intro t; simp [r1, ftdqcHonestR2P1, hbad, hDcard, coords, T, z0]
          have hdis : ∀ t : Fin (2 * k + 1),
              x (coords t) ≠ m0 ⟨(coords t).val, Nat.lt_of_lt_of_le (coords t).isLt (Nat.le_add_right n s)⟩ := by
            intro t
            have hmem : coords t ∈ disagreeSet x z0 := hTsub (T.equivFin.symm (Fin.cast hTc.symm t)).2
            exact (Finset.mem_filter.mp hmem).2
          exact ftdqcMajorityLoop_complete C m0 r1 r0 x S hSk coords hinj hrc hdis
            (2 * k + 1) 0 (by omega) ∅ 0 (fun _ _ => Finset.notMem_empty _) Finset.card_empty (by simp)
        · simp only [↓reduceIte]
          rw [ftdqcCheckGate_eval C 0 (2 * (n + s) + ftdqcLenR1 s n k + 1) _ _ false true tr m1
            (fun w => by simpa using concat4Bits_m1 m1 m0 r1Bits r0 w) x S]
          have hcon1 : TraceGateConsistent C m1 := evalCircuitTrace_gateConsistent C hA x
          split_ifs with hg
          · simp [hcon1 ⟨_, hg⟩]
          · rfl
    · simp [BitQueryTree.leaf, BitQueryTree.eval, BitQueryTree.oracleQueriesOn]
  · -- Soundness + 0-oracle on gate-inconsistent `m1`
    intro x hx m1 r1 S hSk
    dsimp only [ftdqcProt, ftdqcVerifier]
    set m0 := evalCircuitTrace C x
    set r0 := ftdqcHonestR2P0 C x m1
    set r0Bits := encodeFTDQCResp0 s r0
    set tr := concat4Bits m1 m0 r1 r0Bits
    have hm1_out : tr ⟨C.outWire.val, by have := C.outWire.isLt; unfold ftdqcLenR1 ftdqcLenR0; omega⟩ =
        m1 C.outWire := concat4Bits_m1 m1 m0 r1 r0Bits C.outWire
    have hm0_out : tr ⟨(n + s) + C.outWire.val, by have := C.outWire.isLt; unfold ftdqcLenR1 ftdqcLenR0; omega⟩ = false := by
      dsimp only [tr]; rw [concat4Bits_m0 m1 m0 r1 r0Bits C.outWire]
      exact evalCircuit_D0_eq_false C P hrob hx
    have hfl1 : tr ⟨2 * (n + s), by unfold ftdqcLenR1 ftdqcLenR0; omega⟩ =
        r1 ⟨0, by unfold ftdqcLenR1; omega⟩ := by
      have h := concat4Bits_r1 m1 m0 r1 r0Bits ⟨0, by unfold ftdqcLenR1; omega⟩
      simpa [tr] using h
    have hfl0 : tr ⟨2 * (n + s) + ftdqcLenR1 s n k, by unfold ftdqcLenR1 ftdqcLenR0; omega⟩ =
        r0.flag0 := by
      have h := concat4Bits_r0 m1 m0 r1 r0Bits ⟨0, by unfold ftdqcLenR0; omega⟩
      rw [← encodeFTDQCResp0_flag0 (s := s) r0]
      simpa [tr, r0Bits] using h
    simp only [bitQueryTree_eval_readBit, bitQueryTree_oracleQueriesOn_readBit,
      hm1_out, hm0_out, hfl1, hfl0, Bool.false_eq_true, ↓reduceIte]
    cases hm1o : m1 C.outWire
    · simp [BitQueryTree.leaf, BitQueryTree.eval, BitQueryTree.oracleQueriesOn]
    · simp only [↓reduceIte]
      cases hf1 : r1 ⟨0, by unfold ftdqcLenR1; omega⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hbad : ¬ TraceGateConsistent C m1
        · have hr0_flag : r0.flag0 = true := by simp [r0, ftdqcHonestR2P0, hbad]
          have hr0_g : r0.chalGate = (Classical.choose (not_forall.mp hbad)).val := by
            simp [r0, ftdqcHonestR2P0, hbad]
          set g : Fin s := Classical.choose (not_forall.mp hbad)
          have hg_bad : m1 ⟨n + g.val, Nat.add_lt_add_left g.isLt n⟩ ≠
              C.gateOp g (m1 (C.leftWire g)) (m1 (C.rightWire g)) :=
            Classical.choose_spec (not_forall.mp hbad)
          simp only [hr0_flag, ↓reduceIte]
          constructor
          · rw [ftdqcCheckGate_eval C 0 (2 * (n + s) + ftdqcLenR1 s n k + 1) _ _ false true tr m1
              (fun w => by simpa using concat4Bits_m1 m1 m0 r1 r0Bits w) x S]
            have hdec : decodeBits tr (2 * (n + s) + ftdqcLenR1 s n k + 1) (ftdqcBs s)
                (by unfold ftdqcLenR1 ftdqcLenR0; omega) = g.val := by
              refine decodeBits_of_lt_pow tr _ g.val (ftdqcBs s) _
                (Nat.lt_of_lt_of_le g.isLt (Nat.le_pow_clog (by norm_num) s)) ?_
              intro b hb
              have hcat := concat4Bits_r0 m1 m0 r1 r0Bits ⟨1 + b, by unfold ftdqcLenR0; omega⟩
              have hidxEq : (⟨2 * (n + s) + ftdqcLenR1 s n k + 1 + b,
                  by unfold ftdqcLen ftdqcLenR1 ftdqcLenR0; omega⟩ : Fin (ftdqcLen n s k)) =
                  ⟨2 * (n + s) + ftdqcLenR1 s n k + (1 + b),
                    by unfold ftdqcLen ftdqcLenR1 ftdqcLenR0; omega⟩ := by ext; dsimp; omega
              rw [← hr0_g]; dsimp only [tr]; rw [hidxEq, hcat]
              exact encodeFTDQCResp0_chal0 r0 b hb
            rw [hdec]; simp only [g.isLt, ↓reduceDIte]
            have hne : ¬ (m1 ⟨n + g.val, Nat.add_lt_add_left g.isLt n⟩ =
                C.gateOp g (m1 (C.leftWire g)) (m1 (C.rightWire g))) := hg_bad
            simp [hne]
          · intro _
            exact ftdqcCheckGate_oracleQueriesOn C 0 (2 * (n + s) + ftdqcLenR1 s n k + 1) _ _ false true tr x S
        · have hcon1 : TraceGateConsistent C m1 := not_not.mp hbad
          have hr0_flag : r0.flag0 = false := by simp [r0, ftdqcHonestR2P0, hbad]
          simp only [hr0_flag, Bool.false_eq_true, ↓reduceIte]
          refine ⟨?_, fun h => False.elim (h hcon1)⟩
          exact ftdqcMajorityLoop_sound C m1 r1 r0Bits x S hSk (2 * k + 1) 0 (by omega) ∅ 0 (by simp)
      · simp only [↓reduceIte]
        constructor
        · rw [ftdqcCheckGate_eval C (n + s) (2 * (n + s) + 1) _ _ true false tr m0
            (fun w => concat4Bits_m0 m1 m0 r1 r0Bits w) x S]
          have hcon0 : TraceGateConsistent C m0 := evalCircuitTrace_gateConsistent C hA x
          split_ifs with hg
          · simp [hcon0 ⟨_, hg⟩]
          · rfl
        · intro _
          exact ftdqcCheckGate_oracleQueriesOn C (n + s) (2 * (n + s) + 1) _ _ true false tr x S

/-- Complete `MainTheorem3Spec (3b)` assembly. -/
theorem main_thm_3b :
    (∀ (n s k : ℕ) (C : FanIn2Circuit n s) (P : PromisePair n),
      P.Valid → C.Acyclic → CircuitRobust C P (2 * k + 1) →
      ∃ (lenR1 lenR0 : ℕ) (prot : FTDQCProtocol n (n + s) lenR1 lenR0),
        prot.verifier.oracleQueries ≤ 2 * k + 1 ∧
        prot.verifier.transcriptQueries ≤
          2 * (Nat.clog 2 s + 5) + (2 * k + 1) * (Nat.clog 2 n + 2) ∧
        (∀ x ∈ P.D1, ∀ (m0 : Fin (n + s) → Bool) (r0 : Fin lenR0 → Bool) (S : Finset (Fin n)), S.card ≤ k →
          let tr := concat4Bits (prot.honestR1P1 x) m0 (prot.honestR2P1 x m0) r0
          prot.verifier.eval tr x S = true ∧
          (¬ TraceGateConsistent C m0 → prot.verifier.oracleQueriesOn tr x S = 0)) ∧
        (∀ x ∈ P.D0, ∀ (m1 : Fin (n + s) → Bool) (r1 : Fin lenR1 → Bool) (S : Finset (Fin n)), S.card ≤ k →
          let tr := concat4Bits m1 (prot.honestR1P0 x) r1 (prot.honestR2P0 x m1)
          prot.verifier.eval tr x S = false ∧
          (¬ TraceGateConsistent C m1 → prot.verifier.oracleQueriesOn tr x S = 0))) ∧
    (∀ (n k q R : ℕ) (Msg : Type) (P : PromisePair n) (prot : DebateProtocol n Msg R),
      P.D0.Nonempty → P.D1.Nonempty →
      prot.ValidDet P q → DebateAchievesGap P k 0 prot 1 → 2 * k + 1 ≤ q) :=
  ⟨fun _ _ _ C P hP hA hrob => ftdqc_circuit_upper_bound C P hP hA hrob,
   fun _ _ _ _ _ P prot hD0 hD1 hdet hgap => ftdqc_det_lower_bound P prot hD0 hD1 hdet hgap⟩

end FaultTolerantOversight
