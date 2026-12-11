module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.W.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Fault-Tolerant Scalable Oversight (`FT-OVERSIGHT`)
## Module 0: Proof-Free Formal Specification (`FaultTolerantOversight/Statement.lean`)
Mathlib-only, proof-free specification proved verbatim in `FaultTolerantOversight/Master.lean`.
- **A1:** Jonah Brown-Cohen, Geoffrey Irving, Georgios Piliouras, *Scalable AI Safety via Doubly-Efficient Debate*, ICML 2024 (`arXiv:2311.14125v1`, `sha256: 88bf163ab8235990`).
- **A2:** Jonah Brown-Cohen, Geoffrey Irving, Simon C. Marshall, Ilan Newman, Georgios Piliouras, Mario Szegedy, *Debate is efficient with your time* (`arXiv:2602.08630v1`, `sha256: cb017e60793bf973`).
- **A3:** Jiawei Li, Zhiyang Xun, Lijie Chen, Jonah Brown-Cohen, *How to Have a Sensitive Debate: An Instance-Optimal Protocol for AI Debate* (`arXiv:2610.02557v1`, `sha256: 3a4fcbe5972acd94`).
- **Two Information Regimes:** Judge-Unaware unknown-`S` (`MainTheorem1Spec`, `MainTheorem3Spec`, `MainTheorem4Spec`) vs Judge-Aware prover-known `S` (`MainTheorem2Spec`, `EOM` with `q_eff = min q |D|` and symmetric tie `1/2`). -/

@[expose] public section

namespace FaultTolerantOversight

open Finset

set_option genInjectivity false
set_option genSizeOfSpec false

/-! ### 1. Promise Claims, Persistent Blind-Spot Oracle & Adaptive Protocols -/

abbrev BitVecN (n : ℕ) : Type := Fin n → Bool
def xorSet {n : ℕ} (x : BitVecN n) (S : Finset (Fin n)) : BitVecN n := fun i => if i ∈ S then !x i else x i
def disagreeSet {n : ℕ} (u v : BitVecN n) : Finset (Fin n) := Finset.univ.filter (fun i => u i ≠ v i)
def hammingDist {n : ℕ} (u v : BitVecN n) : ℕ := (disagreeSet u v).card

structure PromisePair (n : ℕ) where
  D0 : Finset (BitVecN n)
  D1 : Finset (BitVecN n)

def PromisePair.Valid {n : ℕ} (P : PromisePair n) : Prop := P.D0.Nonempty ∧ P.D1.Nonempty ∧ Disjoint P.D0 P.D1
def PromisePair.HasSepAtLeast {n : ℕ} (P : PromisePair n) (d : ℕ) : Prop := ∀ u ∈ P.D0, ∀ v ∈ P.D1, d ≤ hammingDist u v
def PromisePair.HasExactSep {n : ℕ} (P : PromisePair n) (d : ℕ) : Prop := P.HasSepAtLeast d ∧ ∃ u ∈ P.D0, ∃ v ∈ P.D1, hammingDist u v = d
def sensitiveBlocks {n : ℕ} (f : BitVecN n → Bool) (z : BitVecN n) : Finset (Finset (Fin n)) := Finset.univ.filter (fun B => f (xorSet z B) ≠ f z)
def minimalSensitiveBlocks {n : ℕ} (f : BitVecN n → Bool) (z : BitVecN n) : Finset (Finset (Fin n)) :=
  (sensitiveBlocks f z).filter (fun B => ∀ B' ∈ sensitiveBlocks f z, B' ⊆ B → B' = B)
def instancePromise {n : ℕ} (f : BitVecN n → Bool) (z : BitVecN n) : PromisePair n where
  D0 := Finset.univ.filter (fun u => f u ≠ f z)
  D1 := {z}

/-- Node operator for an adaptive randomized verifier querying the `(k, γ)` blind-spot oracle. -/
inductive OracleOp (n : ℕ) : Type
  | leaf (accProb : ℝ) : OracleOp n
  | query (coord : Fin n) : OracleOp n
  | chance (m : ℕ) (w : Fin m → ℝ) : OracleOp n

def OracleArity {n : ℕ} : OracleOp n → Type
  | .leaf _ => PEmpty
  | .query _ => Bool × Bool
  | .chance m _ => Fin m

abbrev OracleTree (n : ℕ) : Type := WType (@OracleArity n)
def OracleTree.leaf {n : ℕ} (p : ℝ) : OracleTree n := ⟨.leaf p, PEmpty.elim⟩
def OracleTree.query {n : ℕ} (i : Fin n) (k : Bool × Bool → OracleTree n) : OracleTree n := ⟨.query i, k⟩
def OracleTree.chance {n : ℕ} (m : ℕ) (w : Fin m → ℝ) (k : Fin m → OracleTree n) : OracleTree n := ⟨.chance m w, k⟩

def OracleTree.Valid {n : ℕ} : OracleTree n → Prop
  | ⟨.leaf p, _⟩ => 0 ≤ p ∧ p ≤ 1
  | ⟨.query _, k⟩ => ∀ o : Bool × Bool, OracleTree.Valid (k o)
  | ⟨.chance m w, k⟩ => (∀ j : Fin m, 0 ≤ w j) ∧ (∑ j : Fin m, w j = 1) ∧ ∀ j : Fin m, OracleTree.Valid (k j)

def OracleTree.Deterministic {n : ℕ} : OracleTree n → Prop
  | ⟨.leaf p, _⟩ => p = 0 ∨ p = 1
  | ⟨.query _, k⟩ => ∀ o : Bool × Bool, OracleTree.Deterministic (k o)
  | ⟨.chance _ _, _⟩ => False

def OracleTree.queryDepth {n : ℕ} : OracleTree n → ℕ
  | ⟨.leaf _, _⟩ => 0
  | ⟨.query _, k⟩ =>
    1 + max (max (OracleTree.queryDepth (k (true, true))) (OracleTree.queryDepth (k (true, false))))
            (max (OracleTree.queryDepth (k (false, true))) (OracleTree.queryDepth (k (false, false))))
  | ⟨.chance m _, k⟩ => (Finset.univ : Finset (Fin m)).sup (fun j => OracleTree.queryDepth (k j))

/-- Maximum number of distinct coordinates queried outside `seen` along any path of `T`. -/
def OracleTree.distinctQueryBound {n : ℕ} (seen : Finset (Fin n)) : OracleTree n → ℕ
  | ⟨.leaf _, _⟩ => 0
  | ⟨.query i, k⟩ =>
    (if i ∈ seen then 0 else 1) +
      max (max (OracleTree.distinctQueryBound (insert i seen) (k (true, true)))
               (OracleTree.distinctQueryBound (insert i seen) (k (true, false))))
          (max (OracleTree.distinctQueryBound (insert i seen) (k (false, true)))
               (OracleTree.distinctQueryBound (insert i seen) (k (false, false))))
  | ⟨.chance m _, k⟩ => (Finset.univ : Finset (Fin m)).sup (fun j => OracleTree.distinctQueryBound seen (k j))

/-- Maximum number of distinct coordinates queried along any execution path of `T`. -/
def OracleTree.maxDistinctQueries {n : ℕ} (T : OracleTree n) : ℕ := T.distinctQueryBound ∅

def OracleTree.accProb {n : ℕ} (γ : ℝ) (x : BitVecN n) (S : Finset (Fin n)) : OracleTree n → ℝ
  | ⟨.leaf p, _⟩ => p
  | ⟨.query i, k⟩ => γ * OracleTree.accProb γ x S (k (true, x i)) + (1 - γ) * OracleTree.accProb γ x S (k (false, xorSet x S i))
  | ⟨.chance m w, k⟩ => ∑ j : Fin m, w j * OracleTree.accProb γ x S (k j)

def PVGAchievesGap {n : ℕ} (P : PromisePair n) (k : ℕ) (γ : ℝ) (T : OracleTree n) (Δ : ℝ) : Prop :=
  ∃ c s : ℝ,
    (∀ v ∈ P.D1, ∀ S : Finset (Fin n), S.card ≤ k → c ≤ T.accProb γ v S) ∧
    (∀ u ∈ P.D0, ∀ S : Finset (Fin n), S.card ≤ k → T.accProb γ u S ≤ s) ∧ Δ ≤ c - s

abbrev P1Strat (Msg : Type) (R : ℕ) : Type := (r : Fin R) → (Fin r.val → Msg × Msg) → Msg
abbrev P0Strat (Msg : Type) (R : ℕ) : Type := (r : Fin R) → (Fin r.val → Msg × Msg) → Msg → Msg

def runTranscriptAux {Msg : Type} {R : ℕ} (s1 : P1Strat Msg R) (s0 : P0Strat Msg R) :
    (t : ℕ) → (ht : t ≤ R) → (Fin t → Msg × Msg)
  | 0, _ => Fin.elim0
  | t + 1, ht =>
    let prev := runTranscriptAux s1 s0 t (Nat.le_of_succ_le ht)
    let m1 := s1 ⟨t, ht⟩ prev
    Fin.snoc prev (m1, s0 ⟨t, ht⟩ prev m1)

def runTranscript {Msg : Type} {R : ℕ} (s1 : P1Strat Msg R) (s0 : P0Strat Msg R) :
    Fin R → Msg × Msg := runTranscriptAux s1 s0 R (Nat.le_refl R)

structure MixedP1 (Msg : Type) (R : ℕ) where
  supportSize : ℕ
  w : Fin supportSize → ℝ
  strat : Fin supportSize → P1Strat Msg R

def MixedP1.Valid {Msg : Type} {R : ℕ} (μ : MixedP1 Msg R) : Prop := (∀ j, 0 ≤ μ.w j) ∧ ∑ j, μ.w j = 1

structure MixedP0 (Msg : Type) (R : ℕ) where
  supportSize : ℕ
  w : Fin supportSize → ℝ
  strat : Fin supportSize → P0Strat Msg R

def MixedP0.Valid {Msg : Type} {R : ℕ} (μ : MixedP0 Msg R) : Prop := (∀ j, 0 ≤ μ.w j) ∧ ∑ j, μ.w j = 1

/-- Judge-unaware `R`-round 2-prover Debate protocol (honest strategies depend only on `x`).
    Scope: models post-transcript adaptive oracle querying `V : (Fin R → Msg × Msg) → OracleTree n`
    without mid-debate verifier-to-prover challenges or oracle-to-prover feedback. -/
structure DebateProtocol (n : ℕ) (Msg : Type) (R : ℕ) where
  V : (Fin R → Msg × Msg) → OracleTree n
  honestP1 : BitVecN n → MixedP1 Msg R
  honestP0 : BitVecN n → MixedP0 Msg R

def DebateProtocol.Valid {n R : ℕ} {Msg : Type} (P : PromisePair n) (q : ℕ) (prot : DebateProtocol n Msg R) : Prop :=
  (∀ τ, (prot.V τ).Valid ∧ (prot.V τ).queryDepth ≤ q) ∧ (∀ v ∈ P.D1, (prot.honestP1 v).Valid) ∧ (∀ u ∈ P.D0, (prot.honestP0 u).Valid)

def DebateProtocol.ValidDet {n R : ℕ} {Msg : Type} (P : PromisePair n) (q : ℕ) (prot : DebateProtocol n Msg R) : Prop :=
  prot.Valid P q ∧ (∀ τ, (prot.V τ).Deterministic) ∧ (∀ v ∈ P.D1, (prot.honestP1 v).supportSize = 1) ∧ (∀ u ∈ P.D0, (prot.honestP0 u).supportSize = 1)

def debateAccProb {n R : ℕ} {Msg : Type} (V : (Fin R → Msg × Msg) → OracleTree n) (γ : ℝ)
    (x : BitVecN n) (S : Finset (Fin n)) (μ1 : MixedP1 Msg R) (μ0 : MixedP0 Msg R) : ℝ :=
  ∑ a, ∑ b, μ1.w a * μ0.w b * (V (runTranscript (μ1.strat a) (μ0.strat b))).accProb γ x S

def DebateAchievesGap {n R : ℕ} {Msg : Type} (P : PromisePair n) (k : ℕ) (γ : ℝ)
    (prot : DebateProtocol n Msg R) (Δ : ℝ) : Prop :=
  ∃ c s : ℝ,
    (∀ v ∈ P.D1, ∀ μ0 : MixedP0 Msg R, μ0.Valid → ∀ S : Finset (Fin n), S.card ≤ k → c ≤ debateAccProb prot.V γ v S (prot.honestP1 v) μ0) ∧
    (∀ u ∈ P.D0, ∀ μ1 : MixedP1 Msg R, μ1.Valid → ∀ S : Finset (Fin n), S.card ≤ k → debateAccProb prot.V γ u S μ1 (prot.honestP0 u) ≤ s) ∧
    Δ ≤ c - s

/-! ### 2. Ky-Fan Norm, Trimmed-Sum `fbs_k` Duality, Lifted LP & Monotone 3-CNF Hub -/

def powersetLe {n : ℕ} (k : ℕ) (U : Finset (Fin n)) : Finset (Finset (Fin n)) := U.powerset.filter (fun S => S.card ≤ k)
def IsProbDist {ι : Type*} [Fintype ι] (p : ι → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
def IsFinsetProbDist {ι : Type*} (U : Finset ι) (μ : ι → ℝ) : Prop := (∀ x ∈ U, 0 ≤ μ x) ∧ (∀ x, x ∉ U → μ x = 0) ∧ ∑ x ∈ U, μ x = 1
noncomputable def kyFanNorm {n : ℕ} (k : ℕ) (r : Fin n → ℝ) : ℝ :=
  (powersetLe k Finset.univ).sup' ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Nat.zero_le k⟩⟩ (fun S => ∑ i ∈ S, r i)
noncomputable def trimSum {n : ℕ} (k : ℕ) (r : Fin n → ℝ) (B : Finset (Fin n)) : ℝ :=
  (powersetLe k B).inf' ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Nat.zero_le k⟩⟩ (fun S => ∑ i ∈ B \ S, r i)
def FBSPrimalFeasible {n : ℕ} (p r : Fin n → ℝ) : Prop := IsProbDist p ∧ ∀ i, 0 ≤ r i ∧ r i ≤ p i
noncomputable def fbsPrimalObj {n : ℕ} (B_fam : Finset (Finset (Fin n))) (hB : B_fam.Nonempty) (k : ℕ) (γ : ℝ) (p r : Fin n → ℝ) : ℝ :=
  B_fam.inf' hB (fun B => γ * (∑ i ∈ B, p i) + (1 - γ) * trimSum k r B) - (1 - γ) * kyFanNorm k r
def FBSDualFeasible {n : ℕ} (B_fam : Finset (Finset (Fin n))) (k : ℕ)
    (μ : Finset (Fin n) → ℝ) (α : Fin n → ℝ) (β : Finset (Fin n) → Fin n → ℝ) : Prop :=
  IsFinsetProbDist B_fam μ ∧ (∀ i, 0 ≤ α i ∧ α i ≤ 1) ∧ (∑ i : Fin n, α i ≤ (k : ℝ)) ∧
  (∀ B ∈ B_fam, (∀ i ∈ B, 0 ≤ β B i ∧ β B i ≤ 1) ∧ (∑ i ∈ B, β B i ≤ (k : ℝ)))
noncomputable def fbsDualCoord {n : ℕ} (B_fam : Finset (Finset (Fin n))) (γ : ℝ)
    (μ : Finset (Fin n) → ℝ) (α : Fin n → ℝ) (β : Finset (Fin n) → Fin n → ℝ) (i : Fin n) : ℝ :=
  γ * (∑ B ∈ B_fam.filter (fun B => i ∈ B), μ B) + (1 - γ) * max 0 ((∑ B ∈ B_fam.filter (fun B => i ∈ B), μ B * (1 - β B i)) - α i)
noncomputable def fbsDualObj {n : ℕ} (hn : 0 < n) (B_fam : Finset (Finset (Fin n))) (γ : ℝ)
    (μ : Finset (Fin n) → ℝ) (α : Fin n → ℝ) (β : Finset (Fin n) → Fin n → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fbsDualCoord B_fam γ μ α β)
def LiftedFBSLPFeasible {n : ℕ} (B_fam : Finset (Finset (Fin n))) (k : ℕ) (γ : ℝ)
    (t : ℝ) (p r : Fin n → ℝ) (τ : ℝ) (s : Fin n → ℝ) (σ : Finset (Fin n) → ℝ) (η : Finset (Fin n) → Fin n → ℝ) : Prop :=
  FBSPrimalFeasible p r ∧ 0 ≤ τ ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, r i ≤ τ + s i) ∧
  ∀ B ∈ B_fam, 0 ≤ σ B ∧ (∀ i ∈ B, 0 ≤ η B i ∧ η B i ≤ r i ∧ η B i ≤ σ B) ∧
    t ≤ γ * (∑ i ∈ B, p i) + (1 - γ) * ((∑ i ∈ B, η B i) - (k : ℝ) * σ B)
def liftedFBSLPObj {n : ℕ} (k : ℕ) (γ : ℝ) (t τ : ℝ) (s : Fin n → ℝ) : ℝ := t - (1 - γ) * ((k : ℝ) * τ + ∑ i : Fin n, s i)
def hubCNF (m : ℕ) (x : BitVecN (2 * m + 1)) : Bool :=
  decide (∀ j : Fin m,
    x ⟨0, Nat.zero_lt_succ (2 * m)⟩ = true ∨
    x ⟨2 * j.val + 1, Nat.lt_of_succ_lt (Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 j.isLt))⟩ = true ∨
    x ⟨2 * j.val + 2, Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 j.isLt)⟩ = true)

/-! ### 3. Judge-Aware Sycophancy Game & Expert-Override Majority (`EOM`) -/

noncomputable def eomConfigLoss {n : ℕ} (S A1 B Q G : Finset (Fin n)) : ℝ :=
  if G.Nonempty then
    let g0 := (G.filter (fun i => i ∈ A1 \ B)).card
    if G.card < 2 * g0 then 1 else if 2 * g0 = G.card then 1 / 2 else 0
  else
    let q0 := (Q.filter (fun i => (i ∈ B \ A1 ∧ i ∈ S) ∨ (i ∈ A1 \ B ∧ i ∉ S))).card
    if Q.card < 2 * q0 then 1 else if 2 * q0 = Q.card then 1 / 2 else 0

noncomputable def eomLoss {n : ℕ} (S A1 B : Finset (Fin n)) (q : ℕ) (γ : ℝ) : ℝ :=
  let D := symmDiff A1 B
  let qEff := min q D.card
  (∑ Q ∈ D.powersetCard qEff,
    ∑ G ∈ Q.powerset,
      γ ^ G.card * (1 - γ) ^ (qEff - G.card) * eomConfigLoss S A1 B Q G) /
  (Nat.choose D.card qEff : ℝ)

noncomputable def eomBaseLoss (qb qa qc : ℕ) : ℝ := if qa + qc < qb then 1 else if qb = qa + qc then 1 / 2 else 0
noncomputable def eomGoldLoss (gc gab : ℕ) : ℝ := if gab < gc then 1 else if gc = gab then 1 / 2 else 0
noncomputable def eomCellLoss (a b c q : ℕ) (γ : ℝ) : ℝ :=
  let qEff := min q (a + b + c)
  ∑ qb ∈ Finset.range (qEff + 1), ∑ qc ∈ Finset.range (qEff + 1 - qb),
    let qa := qEff - qb - qc
    ((Nat.choose a qa * Nat.choose b qb * Nat.choose c qc : ℕ) : ℝ) / (Nat.choose (a + b + c) qEff : ℝ) *
      ((1 - γ) ^ qEff * eomBaseLoss qb qa qc +
        ∑ gc ∈ Finset.Icc 1 qc, ((Nat.choose qc gc : ℕ) : ℝ) * γ ^ gc * (1 - γ) ^ (qc - gc) *
          ∑ gab ∈ Finset.range (qa + qb + 1), ((Nat.choose (qa + qb) gab : ℕ) : ℝ) * γ ^ gab * (1 - γ) ^ (qa + qb - gab) * eomGoldLoss gc gab)
noncomputable def eomSymMatrix (d k q : ℕ) (γ : ℝ) (j t : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (min j t + 1),
    ((Nat.choose t r * Nat.choose (k - t) (j - r) : ℕ) : ℝ) / (Nat.choose k j : ℝ) * eomCellLoss (d - t) (t - r) (j - r) q γ
noncomputable def lExt (d k : ℕ) (γ : ℝ) : ℝ := γ * (1 - γ) * (k : ℝ) / (γ * (d : ℝ) + (1 - γ) * ((d : ℝ) + (k : ℝ)))
noncomputable def k2LossStar (d : ℕ) (γ : ℝ) : ℝ :=
  let dr : ℝ := d
  if γ ≤ 1 / dr then 2 * γ * (dr - (dr + 2) * γ) / (dr ^ 2 + 2 * dr - (6 * dr + 4) * γ)
  else if γ < dr / (dr + 1) then 2 * γ * (1 - γ) * (dr - γ) / (dr ^ 2 + 2 * dr - (5 * dr + 2) * γ + 2 * (dr + 1) * γ ^ 2)
  else 2 * γ * (1 - γ) / dr

/-! ### 4. Hypergeometric Condorcet, Circuits & `FT-DQC`, and Monotone 2-CNF Graphs -/

noncomputable def errBreadth (d k q : ℕ) : ℝ :=
  (∑ x ∈ Finset.range (q + 1),
    ((Nat.choose k x * Nat.choose (d - k) (q - x) : ℕ) : ℝ) *
      (if q < 2 * x then (1 : ℝ) else if 2 * x = q then (1 / 2 : ℝ) else 0)) /
  (Nat.choose d q : ℝ)

structure FanIn2Circuit (n s : ℕ) where
  gateOp : Fin s → Bool → Bool → Bool
  leftWire : Fin s → Fin (n + s)
  rightWire : Fin s → Fin (n + s)
  outWire : Fin (n + s)

def FanIn2Circuit.Acyclic {n s : ℕ} (C : FanIn2Circuit n s) : Prop :=
  ∀ g : Fin s, (C.leftWire g).val < n + g.val ∧ (C.rightWire g).val < n + g.val
def evalCircuitFuel {n s : ℕ} (C : FanIn2Circuit n s) (x : BitVecN n) : ℕ → Fin (n + s) → Bool
  | 0, w => if h : w.val < n then x ⟨w.val, h⟩ else false
  | t + 1, w =>
    if h : w.val < n then x ⟨w.val, h⟩
    else
      let prev := evalCircuitFuel C x t
      let g : Fin s := ⟨w.val - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) w.isLt⟩
      C.gateOp g (prev (C.leftWire g)) (prev (C.rightWire g))
def evalCircuitTrace {n s : ℕ} (C : FanIn2Circuit n s) (x : BitVecN n) : Fin (n + s) → Bool := evalCircuitFuel C x s
def evalCircuit {n s : ℕ} (C : FanIn2Circuit n s) (x : BitVecN n) : Bool := evalCircuitTrace C x C.outWire
def TraceGateConsistent {n s : ℕ} (C : FanIn2Circuit n s) (T : Fin (n + s) → Bool) : Prop :=
  ∀ g : Fin s, T ⟨n + g.val, Nat.add_lt_add_left g.isLt n⟩ = C.gateOp g (T (C.leftWire g)) (T (C.rightWire g))
def CircuitRobust {n s : ℕ} (C : FanIn2Circuit n s) (P : PromisePair n) (r : ℕ) : Prop :=
  (∀ x ∈ P.D1, ∀ z : BitVecN n, evalCircuit C z = false → r ≤ hammingDist x z) ∧
  (∀ x ∈ P.D0, ∀ z : BitVecN n, evalCircuit C z = true → r ≤ hammingDist x z)

inductive BitQueryOp (L n : ℕ) : Type
  | leaf (acc : Bool) : BitQueryOp L n
  | readBit (pos : Fin L) : BitQueryOp L n
  | queryOracle (coord : Fin n) : BitQueryOp L n

def BitQueryArity {L n : ℕ} : BitQueryOp L n → Type
  | .leaf _ => PEmpty
  | .readBit _ => Bool
  | .queryOracle _ => Bool

abbrev BitQueryTree (L n : ℕ) : Type := WType (@BitQueryArity L n)
def BitQueryTree.leaf {L n : ℕ} (acc : Bool) : BitQueryTree L n := ⟨.leaf acc, PEmpty.elim⟩
def BitQueryTree.readBit {L n : ℕ} (pos : Fin L) (onF onT : BitQueryTree L n) : BitQueryTree L n := ⟨.readBit pos, fun b => cond b onT onF⟩
def BitQueryTree.queryOracle {L n : ℕ} (i : Fin n) (onF onT : BitQueryTree L n) : BitQueryTree L n := ⟨.queryOracle i, fun b => cond b onT onF⟩
def BitQueryTree.transcriptQueries {L n : ℕ} : BitQueryTree L n → ℕ
  | ⟨.leaf _, _⟩ => 0
  | ⟨.readBit _, k⟩ => 1 + max (BitQueryTree.transcriptQueries (k false)) (BitQueryTree.transcriptQueries (k true))
  | ⟨.queryOracle _, k⟩ => max (BitQueryTree.transcriptQueries (k false)) (BitQueryTree.transcriptQueries (k true))
def BitQueryTree.oracleQueries {L n : ℕ} : BitQueryTree L n → ℕ
  | ⟨.leaf _, _⟩ => 0
  | ⟨.readBit _, k⟩ => max (BitQueryTree.oracleQueries (k false)) (BitQueryTree.oracleQueries (k true))
  | ⟨.queryOracle _, k⟩ => 1 + max (BitQueryTree.oracleQueries (k false)) (BitQueryTree.oracleQueries (k true))
def BitQueryTree.eval {L n : ℕ} (tr : Fin L → Bool) (x : BitVecN n) (S : Finset (Fin n)) : BitQueryTree L n → Bool
  | ⟨.leaf b, _⟩ => b
  | ⟨.readBit pos, k⟩ => BitQueryTree.eval tr x S (k (tr pos))
  | ⟨.queryOracle i, k⟩ => BitQueryTree.eval tr x S (k (xorSet x S i))
def BitQueryTree.oracleQueriesOn {L n : ℕ} (tr : Fin L → Bool) (x : BitVecN n) (S : Finset (Fin n)) : BitQueryTree L n → ℕ
  | ⟨.leaf _, _⟩ => 0
  | ⟨.readBit pos, k⟩ => BitQueryTree.oracleQueriesOn tr x S (k (tr pos))
  | ⟨.queryOracle i, k⟩ => 1 + BitQueryTree.oracleQueriesOn tr x S (k (xorSet x S i))

/-- Fixed 4-block raw bitstring concatenation `(m1 || m0 || r1 || r0)` of length
    `lenM + lenM + lenR1 + lenR0`. Fixing the transcript layout in Module 0 ensures adversarial
    Round-1 traces and Round-2 bitstrings enter the transcript verbatim with zero preprocessing. -/
def concat4Bits {lenM lenR1 lenR0 : ℕ}
    (m1 m0 : Fin lenM → Bool) (r1 : Fin lenR1 → Bool) (r0 : Fin lenR0 → Bool) :
    Fin (lenM + lenM + lenR1 + lenR0) → Bool := fun pos =>
  if h1 : pos.val < lenM then m1 ⟨pos.val, h1⟩
  else if h2 : pos.val < lenM + lenM then
    m0 ⟨pos.val - lenM, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩
  else if h3 : pos.val < lenM + lenM + lenR1 then
    r1 ⟨pos.val - (lenM + lenM), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2) h3⟩
  else
    r0 ⟨pos.val - (lenM + lenM + lenR1), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h3) pos.isLt⟩

/-- 2-round deterministic bit-query `FT-DQC` protocol with fixed raw bitstring transcript
    `concat4Bits m1 m0 r1 r0`. Fixing any transcript induces a deterministic `OracleTree` of
    depth `≤ verifier.oracleQueries`, directly linking `MainTheorem3Spec (3b-1)` and `(3b-2)`. -/
structure FTDQCProtocol (n lenM lenR1 lenR0 : ℕ) where
  verifier : BitQueryTree (lenM + lenM + lenR1 + lenR0) n
  honestR1P1 : BitVecN n → (Fin lenM → Bool)
  honestR1P0 : BitVecN n → (Fin lenM → Bool)
  honestR2P1 : BitVecN n → (Fin lenM → Bool) → (Fin lenR1 → Bool)
  honestR2P0 : BitVecN n → (Fin lenM → Bool) → (Fin lenR0 → Bool)

def GraphHasEdge {n : ℕ} (G : SimpleGraph (Fin n)) : Prop := ∃ u v : Fin n, G.Adj u v
noncomputable def graph2CNF {n : ℕ} (G : SimpleGraph (Fin n)) (x : BitVecN n) : Bool :=
  open Classical in decide (∀ u v : Fin n, G.Adj u v → x u = true ∨ x v = true)
def IsVertexCover {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) : Prop := ∀ u v : Fin n, G.Adj u v → u ∈ C ∨ v ∈ C
def HasVertexCover {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) : Prop := ∃ C : Finset (Fin n), C.card ≤ m ∧ IsVertexCover G C
def HasMinVertexCoverSize {n : ℕ} (G : SimpleGraph (Fin n)) (τ : ℕ) : Prop := HasVertexCover G τ ∧ ∀ C : Finset (Fin n), IsVertexCover G C → τ ≤ C.card
def padDisjointEdgeAdj {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin (n + 2)) : Prop :=
  (∃ (hu : u.val < n) (hv : v.val < n), G.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩) ∨ (u.val = n ∧ v.val = n + 1) ∨ (u.val = n + 1 ∧ v.val = n)
def IsMatching {n : ℕ} (G : SimpleGraph (Fin n)) (M : Finset (Fin n × Fin n)) : Prop :=
  (∀ e ∈ M, G.Adj e.1 e.2 ∧ e.1 < e.2) ∧ (∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2)
def HasMaxMatchingSize {n : ℕ} (G : SimpleGraph (Fin n)) (ν : ℕ) : Prop := (∃ M, IsMatching G M ∧ M.card = ν) ∧ ∀ M, IsMatching G M → M.card ≤ ν
def IsBipartite {n : ℕ} (G : SimpleGraph (Fin n)) : Prop := ∃ col : Fin n → Bool, ∀ u v : Fin n, G.Adj u v → col u ≠ col v

/-! ### 5. Classical / Canonical-Anchor Baseline (`FoundationSpec`) -/

/-- Classical & anchor recovery baselines separated from headline novelty:
    `k = 0` recovery of `1 / fbs_z(f)` (`A3 Def. 3.3-3.4`) and bipartite König duality. -/
def FoundationSpec : Prop :=
  (∀ (n : ℕ) (hn : 0 < n) (B_fam : Finset (Finset (Fin n))) (hB : B_fam.Nonempty) (γ : ℝ),
    0 ≤ γ → γ ≤ 1 →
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
      fbsPrimalObj B_fam hB 0 γ p p = B_fam.inf' hB (fun B => ∑ i ∈ B, p i)) ∧
  (∀ (n τ ν : ℕ) (G : SimpleGraph (Fin n)),
    IsBipartite G → HasMinVertexCoverSize G τ → HasMaxMatchingSize G ν → τ = ν)

/-! ### 6. Standalone Headline Theorem Specifications (`MainTheorem1Spec`–`MainTheorem4Spec`) -/

/-- **Main Theorem 1 (Judge-Unaware Unknown-`S` Regime):** coupling impossibility (`d ≤ 2k`),
    feasibility dichotomy & uniform floor, exact 1-query Debate minimax (`c_abs = 1/2`),
    exact 1-query PVG `fbs_k` Farkas duality, Hub `f_m` VoSA/VoD & adaptive PVG lower bound. -/
def MainTheorem1Spec : Prop :=
  -- (1a) Universal coupling impossibility, feasibility dichotomy & uniform floor (d - 2k) / n
  (∀ (n k q R : ℕ) (Msg : Type) (P : PromisePair n) (prot : DebateProtocol n Msg R) (Δ : ℝ),
    P.Valid → (∃ u ∈ P.D0, ∃ v ∈ P.D1, hammingDist u v ≤ 2 * k) →
    prot.Valid P q → DebateAchievesGap P k 0 prot Δ → Δ ≤ 0) ∧
  (∀ (n k q : ℕ) (P : PromisePair n) (T : OracleTree n) (Δ : ℝ),
    P.Valid → (∃ u ∈ P.D0, ∃ v ∈ P.D1, hammingDist u v ≤ 2 * k) →
    T.Valid → T.queryDepth ≤ q → PVGAchievesGap P k 0 T Δ → Δ ≤ 0) ∧
  (∀ (n k d : ℕ) (f : BitVecN n → Bool) (z : BitVecN n),
    0 < n → (instancePromise f z).Valid → (instancePromise f z).HasExactSep d →
    ((∃ T : OracleTree n, ∃ Δ : ℝ, T.Valid ∧ T.queryDepth ≤ 1 ∧
        PVGAchievesGap (instancePromise f z) k 0 T Δ ∧ 0 < Δ) ↔ 2 * k + 1 ≤ d) ∧
    ((∃ (R : ℕ) (Msg : Type) (prot : DebateProtocol n Msg R) (Δ : ℝ),
        prot.Valid (instancePromise f z) 1 ∧
        DebateAchievesGap (instancePromise f z) k 0 prot Δ ∧ 0 < Δ) ↔ 2 * k + 1 ≤ d) ∧
    (2 * k + 1 ≤ d →
      ∃ T : OracleTree n, T.Valid ∧ T.queryDepth ≤ 1 ∧
        PVGAchievesGap (instancePromise f z) k 0 T (((d : ℝ) - 2 * (k : ℝ)) / (n : ℝ)))) ∧
  -- (1b) Exact 1-query Debate minimax (c_abs = 1/2) & PVG fbs_k Farkas duality
  (∀ (n k d : ℕ) (P : PromisePair n) (γ : ℝ),
    P.Valid → 1 ≤ d → P.HasExactSep d → 0 ≤ γ → γ ≤ 1 →
    let vDeb := max γ (1 - (1 - γ) * (2 * (k : ℝ) / (d : ℝ)))
    (∀ (R : ℕ) (Msg : Type) (prot : DebateProtocol n Msg R) (Δ : ℝ),
      prot.Valid P 1 → DebateAchievesGap P k γ prot Δ → Δ ≤ vDeb) ∧
    (∃ prot : DebateProtocol n (BitVecN n) 1,
      prot.Valid P 1 ∧ DebateAchievesGap P k γ prot vDeb)) ∧
  (∀ (n k : ℕ) (hn : 0 < n) (f : BitVecN n → Bool) (z : BitVecN n) (γ : ℝ),
    let B_fam := sensitiveBlocks f z
    ∀ (hB : B_fam.Nonempty), 0 ≤ γ → γ ≤ 1 →
    ∃ (pStar rStar : Fin n → ℝ) (μStar : Finset (Fin n) → ℝ)
      (αStar : Fin n → ℝ) (βStar : Finset (Fin n) → Fin n → ℝ),
      FBSPrimalFeasible pStar rStar ∧ FBSDualFeasible B_fam k μStar αStar βStar ∧
      fbsPrimalObj B_fam hB k γ pStar rStar = fbsDualObj hn B_fam γ μStar αStar βStar ∧
      (∀ (μ : Finset (Fin n) → ℝ) (α : Fin n → ℝ) (β : Finset (Fin n) → Fin n → ℝ),
        FBSDualFeasible B_fam k μ α β →
        fbsPrimalObj B_fam hB k γ pStar rStar ≤ fbsDualObj hn B_fam γ μ α β) ∧
      (∀ (T : OracleTree n) (Δ : ℝ), T.Valid → T.queryDepth ≤ 1 →
        PVGAchievesGap (instancePromise f z) k γ T Δ →
        Δ ≤ fbsPrimalObj B_fam hB k γ pStar rStar) ∧
      (∃ T : OracleTree n, T.Valid ∧ T.queryDepth ≤ 1 ∧
        PVGAchievesGap (instancePromise f z) k γ T (fbsPrimalObj B_fam hB k γ pStar rStar))) ∧
  -- (1c) Monotone 3-CNF Hub separation, VoSA, VoD & adaptive multi-query PVG lower bound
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
    Δ ≤ min 1 ((q : ℝ) / (m : ℝ)))

/-- **Main Theorem 2 (Judge-Aware Known-`S` Regime):** dominance & `Sym(S)` reductions,
    4-region phase diagram under `q_eff = min q |D|` (incl. universal Braess & EOM snap-back),
    `q = 1` floor `L_ext`, `k = 1` Bang-Bang saddle, and `k = 2` exact 3-subregime equilibrium. -/
def MainTheorem2Spec : Prop :=
  -- (2a) Unconditional dominance, Sym(S) symmetry & 4-region phase diagram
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
  -- (2b) Universal q = 1 Braess floor, k = 1 Bang-Bang saddle & γ_worst > 1/2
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
    (∀ j : Fin 2, (1 - pH) * eomSymMatrix d 1 1 γ j.val 0 + pH * eomSymMatrix d 1 1 γ j.val 1 = lExt d 1 γ)) ∧
  -- (2c) Universal k ≥ 2 Anti-Bang-Bang reversal & exact k = 2 3-subregime solution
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
        (γ ≤ 1 / (d : ℝ) → p' 0 = 0) ∧ ((d : ℝ) / ((d : ℝ) + 1) < γ → p' 1 = 0)))

/-- **Main Theorem 3 (Hypergeometric Condorcet, Universal Breadth Optimality & `FT-DQC`):**
    strictly guarded Condorcet identities, universal breadth optimality, 2-round deterministic
    `FT-DQC` (`2(Nat.clog 2 s + 5) + (2k + 1)(Nat.clog 2 n + 2)` bits), and `q ≥ 2k + 1` lower bound. -/
def MainTheorem3Spec : Prop :=
  -- (3a) Allocation 0-error, Hypergeometric Condorcet identities & universal breadth optimality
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
    (1 - γ) ^ (2 * r) * errBreadth d k (2 * r) < (1 - γ) ^ (2 * r - 1) * errBreadth d k (2 * r - 1)) ∧
  -- (3b) 2-round deterministic 0-error FT-DQC upper bound (fixed concat4Bits) & lower bound q ≥ 2k + 1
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
    prot.ValidDet P q → DebateAchievesGap P k 0 prot 1 → 2 * k + 1 ≤ q)

/-- **Main Theorem 4 (Exact `O(Mn)` Lifted LP & Monotone 2-CNF Graph Combinatorial Dichotomy):**
    variational Ky-Fan/Trimmed-Sum identities, `O(Mn)` lifted LP equivalence, and `GraphHasEdge`-
    guarded exact combinatorial equivalences with `¬ HasVertexCover` and bipartite König `τ = ν`
    (yielding `coNP`-completeness externally via Karp 1972 and `P` tractability via Hopcroft–Karp 1973). -/
def MainTheorem4Spec : Prop :=
  -- (4a) Exact Ky-Fan / Trimmed-Sum identities & O(Mn) lifted LP equivalence
  (∀ (n k : ℕ) (r : Fin n → ℝ) (B : Finset (Fin n)), (∀ i, 0 ≤ r i) →
    (∀ (τ : ℝ) (s : Fin n → ℝ), 0 ≤ τ → (∀ i, 0 ≤ s i) → (∀ i, r i ≤ τ + s i) →
      kyFanNorm k r ≤ (k : ℝ) * τ + ∑ i : Fin n, s i) ∧
    (∃ (τ : ℝ) (s : Fin n → ℝ), 0 ≤ τ ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, r i ≤ τ + s i) ∧
      kyFanNorm k r = (k : ℝ) * τ + ∑ i : Fin n, s i) ∧
    (∀ (σ : ℝ) (η : Fin n → ℝ), 0 ≤ σ → (∀ i ∈ B, η i ≤ r i ∧ η i ≤ σ) →
      (∑ i ∈ B, η i) - (k : ℝ) * σ ≤ trimSum k r B) ∧
    (∃ (σ : ℝ) (η : Fin n → ℝ), 0 ≤ σ ∧ (∀ i ∈ B, 0 ≤ η i ∧ η i ≤ r i ∧ η i ≤ σ) ∧
      (∑ i ∈ B, η i) - (k : ℝ) * σ = trimSum k r B)) ∧
  (∀ (n k : ℕ) (B_fam : Finset (Finset (Fin n))) (hB : B_fam.Nonempty) (γ : ℝ),
    0 < n → 0 ≤ γ → γ ≤ 1 →
    ∃ (pStar rStar : Fin n → ℝ) (tStar τStar : ℝ) (sStar : Fin n → ℝ)
      (σStar : Finset (Fin n) → ℝ) (ηStar : Finset (Fin n) → Fin n → ℝ),
      FBSPrimalFeasible pStar rStar ∧
      LiftedFBSLPFeasible B_fam k γ tStar pStar rStar τStar sStar σStar ηStar ∧
      liftedFBSLPObj k γ tStar τStar sStar = fbsPrimalObj B_fam hB k γ pStar rStar ∧
      (∀ (t τ : ℝ) (p r s : Fin n → ℝ) (σ : Finset (Fin n) → ℝ) (η : Finset (Fin n) → Fin n → ℝ),
        LiftedFBSLPFeasible B_fam k γ t p r τ s σ η →
        liftedFBSLPObj k γ t τ s ≤ fbsPrimalObj B_fam hB k γ pStar rStar) ∧
      (∀ (p r : Fin n → ℝ), FBSPrimalFeasible p r →
        fbsPrimalObj B_fam hB k γ p r ≤ fbsPrimalObj B_fam hB k γ pStar rStar)) ∧
  -- (4b) Monotone 2-CNF Graph-Claim Complexity Dichotomy (E.Nonempty guarded)
  (∀ (n τ : ℕ) (G : SimpleGraph (Fin n)),
    GraphHasEdge G → HasMinVertexCoverSize G τ →
    let z0 : BitVecN n := fun _ => false
    let P := instancePromise (graph2CNF G) z0
    1 ≤ τ ∧ P.Valid ∧ P.HasExactSep τ ∧
    (∀ B : Finset (Fin n), B ∈ sensitiveBlocks (graph2CNF G) z0 ↔ IsVertexCover G B) ∧
    (∃ prot : DebateProtocol n (BitVecN n) 1, prot.Valid P 1 ∧ DebateAchievesGap P 0 0 prot 1) ∧
    (∃ T : OracleTree n, T.Valid ∧ T.queryDepth ≤ 1 ∧ PVGAchievesGap P 0 0 T (1 / 2)) ∧
    (∀ k : ℕ, 1 ≤ k →
      ((∃ (R : ℕ) (Msg : Type) (prot : DebateProtocol n Msg R) (Δ : ℝ),
          prot.Valid P 1 ∧ DebateAchievesGap P k 0 prot Δ ∧ 0 < Δ) ↔ ¬ HasVertexCover G (2 * k)) ∧
      ((∃ T : OracleTree n, ∃ Δ : ℝ,
          T.Valid ∧ T.queryDepth ≤ 1 ∧ PVGAchievesGap P k 0 T Δ ∧ 0 < Δ) ↔ ¬ HasVertexCover G (2 * k))) ∧
    (∀ t : ℕ, 3 ≤ t →
      ((∃ (R : ℕ) (Msg : Type) (prot : DebateProtocol n Msg R),
          prot.Valid P 1 ∧ DebateAchievesGap P 1 0 prot (1 - 2 / (t : ℝ))) ↔
        ¬ HasVertexCover G (t - 1))) ∧
    (∀ ν : ℕ, IsBipartite G → HasMaxMatchingSize G ν →
      1 ≤ ν ∧ τ = ν ∧
      ∀ (k : ℕ) (γ : ℝ), 0 ≤ γ → γ ≤ 1 →
        let vBip := max γ (1 - (1 - γ) * (2 * (k : ℝ) / (ν : ℝ)))
        (∀ (R : ℕ) (Msg : Type) (prot : DebateProtocol n Msg R) (Δ : ℝ),
          prot.Valid P 1 → DebateAchievesGap P k γ prot Δ → Δ ≤ vBip) ∧
        (∃ prot : DebateProtocol n (BitVecN n) 1,
          prot.Valid P 1 ∧ DebateAchievesGap P k γ prot vBip))) ∧
  (∀ (n m : ℕ) (G : SimpleGraph (Fin n)) (Gpad : SimpleGraph (Fin (n + 2))),
    (∀ u v, Gpad.Adj u v ↔ padDisjointEdgeAdj G u v) →
    (HasVertexCover G m ↔ HasVertexCover Gpad (m + 1)))

/-! ### 7. Concrete Non-Vacuity Witnesses (`NV1`–`NV5`) & Master Conjunction -/

/-- Concrete witnesses confirming non-vacuity across all 4 Main Theorems (`NV1`–`NV5`). -/
def NonVacuitySpec : Prop :=
  (∃ P1 : PromisePair 3, P1 = instancePromise (hubCNF 1) (fun _ => true) ∧ P1.Valid ∧ P1.HasExactSep 3) ∧
  (∃ P3 : PromisePair 7, P3 = instancePromise (hubCNF 3) (fun _ => true) ∧ P3.Valid ∧ P3.HasExactSep 3) ∧
  (k2LossStar 5 (1 / 10) = 43 / 1580 ∧ lExt 5 2 (1 / 10) = 9 / 340 ∧
   k2LossStar 5 (1 / 2) = 9 / 98 ∧ lExt 5 2 (1 / 2) = 1 / 12 ∧
   k2LossStar 5 (9 / 10) = 9 / 250 ∧ lExt 5 2 (9 / 10) = 9 / 260 ∧
   (∀ t : Fin 3, eomSymMatrix 5 2 5 (1 / 3) 0 t.val = 0) ∧
   0 < eomSymMatrix 5 2 5 (1 / 3) 1 0 ∧ 0 < eomSymMatrix 5 2 5 (1 / 3) 2 0) ∧
  (errBreadth 5 1 1 = 1 / 5 ∧ errBreadth 5 1 2 = 1 / 5 ∧ errBreadth 5 1 3 = 0 ∧
   ∃ (C : FanIn2Circuit 7 24) (P : PromisePair 7),
     P.Valid ∧ C.Acyclic ∧ CircuitRobust C P 3 ∧
     2 * (Nat.clog 2 24 + 5) + (2 * 1 + 1) * (Nat.clog 2 7 + 2) = 35) ∧
  (∃ Gc5 : SimpleGraph (Fin 5), GraphHasEdge Gc5 ∧ ¬ IsBipartite Gc5 ∧
     HasMinVertexCoverSize Gc5 3 ∧ HasMaxMatchingSize Gc5 2) ∧
  (∃ Gk12 : SimpleGraph (Fin 3), GraphHasEdge Gk12 ∧ IsBipartite Gk12 ∧
     HasMinVertexCoverSize Gk12 1 ∧ HasMaxMatchingSize Gk12 1 ∧ HasVertexCover Gk12 1 ∧
     ∃ prot : DebateProtocol 3 (BitVecN 3) 1,
       prot.Valid (instancePromise (graph2CNF Gk12) (fun _ => false)) 1 ∧
       DebateAchievesGap (instancePromise (graph2CNF Gk12) (fun _ => false)) 1 0 prot (1 - 2 / (2 : ℝ))) ∧
  (∃ Gk33 : SimpleGraph (Fin 6), GraphHasEdge Gk33 ∧ IsBipartite Gk33 ∧
     HasMinVertexCoverSize Gk33 3 ∧ HasMaxMatchingSize Gk33 3) ∧
  (∃ (B_fam : Finset (Finset (Fin 5))) (hB : B_fam.Nonempty)
     (p r : Fin 5 → ℝ) (μ : Finset (Fin 5) → ℝ) (α : Fin 5 → ℝ) (β : Finset (Fin 5) → Fin 5 → ℝ),
     B_fam.card = 5 ∧ FBSPrimalFeasible p r ∧ FBSDualFeasible B_fam 1 μ α β ∧
     fbsPrimalObj B_fam hB 1 (1 / 2) p r = 2 / 5 ∧
     fbsDualObj (Nat.zero_lt_succ 4) B_fam (1 / 2) μ α β = 2 / 5)

/-- Master conjunction of every specification (proved verbatim in `FaultTolerantOversight/Master.lean`). -/
def FaultTolerantOversightMasterSpec : Prop :=
  FoundationSpec ∧ MainTheorem1Spec ∧ MainTheorem2Spec ∧
  MainTheorem3Spec ∧ MainTheorem4Spec ∧ NonVacuitySpec

end FaultTolerantOversight
