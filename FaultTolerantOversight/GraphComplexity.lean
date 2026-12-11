module

public import FaultTolerantOversight.Statement
public import FaultTolerantOversight.MinimaxCore
public import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic

/-!
# Fault-Tolerant Scalable Oversight (`FT-OVERSIGHT`)
## Module 8: Monotone 2-CNF Graph-Claim Complexity Dichotomy & Bipartite König Duality (`FaultTolerantOversight/GraphComplexity.lean`)

Establishes `FoundationSpec` Part 2 and `MainTheorem4Spec (4b)`:
1. Monotone 2-CNF `graph2CNF G` characterization at `z0 = 0^n`: sensitive blocks equal vertex covers
   of `G`, `d_{0^n}(f_G) = τ(G) ≥ 1` under `GraphHasEdge G`, and disjoint-edge padding
   `HasVertexCover G m ↔ HasVertexCover (G ⊔ K_2) (m + 1)`.
2. `k = 0` tractability (`Δ_1^{Deb} = 1`, `Δ_1^{PVG} ≥ 1/2`), variable-`k` feasibility jump
   (`Δ > 0 ↔ ¬ HasVertexCover G (2k)`), and fixed-`k = 1` threshold jump
   (`Δ_1^{Deb} ≥ 1 - 2/t ↔ ¬ HasVertexCover G (t - 1)` for `t ≥ 3`).
3. Bipartite König duality `τ(G) = ν(G)` via double-Hall (`Finset.all_card_le_biUnion_card_iff_existsInjective'`)
   and exact bipartite Debate minimax formula `max(γ, 1 - (1 - γ) * 2k / ν(G))`.
-/

@[expose] public section

namespace FaultTolerantOversight

open Finset

/-! ### 1. Monotone 2-CNF Vertex Covers, Exact Separation & `G ⊔ K_2` Padding -/

lemma graph2CNF_zero_eq_false {n : ℕ} (G : SimpleGraph (Fin n)) (hE : GraphHasEdge G) :
    graph2CNF G (fun _ => false) = false := by
  classical
  unfold graph2CNF
  rw [decide_eq_false_iff_not]
  intro h
  rcases hE with ⟨u, v, huv⟩
  rcases h u v huv with h1 | h2
  · simp at h1
  · simp at h2

lemma graph2CNF_xor_zero_eq_true_iff {n : ℕ} (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) :
    graph2CNF G (xorSet (fun _ => false) B) = true ↔ IsVertexCover G B := by
  classical
  unfold graph2CNF IsVertexCover
  rw [decide_eq_true_eq]
  constructor
  · intro h u v huv
    rcases h u v huv with hu | hv
    · left; unfold xorSet at hu; by_contra hnot; simp [hnot] at hu
    · right; unfold xorSet at hv; by_contra hnot; simp [hnot] at hv
  · intro h u v huv
    rcases h u v huv with hu | hv
    · left; unfold xorSet; simp [hu]
    · right; unfold xorSet; simp [hv]

lemma mem_sensitiveBlocks_graph2CNF_iff {n : ℕ} (G : SimpleGraph (Fin n)) (hE : GraphHasEdge G)
    (B : Finset (Fin n)) :
    B ∈ sensitiveBlocks (graph2CNF G) (fun _ => false) ↔ IsVertexCover G B := by
  unfold sensitiveBlocks
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ B), graph2CNF_zero_eq_false G hE]
  rw [← graph2CNF_xor_zero_eq_true_iff G B]
  cases graph2CNF G (xorSet (fun _ => false) B) <;> simp

lemma graph2CNF_instancePromise_valid {n : ℕ} (G : SimpleGraph (Fin n)) (hE : GraphHasEdge G) :
    (instancePromise (graph2CNF G) (fun _ => false)).Valid := by
  let z0 : BitVecN n := fun _ => false
  refine ⟨?_, Finset.singleton_nonempty z0, ?_⟩
  · refine ⟨xorSet z0 Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [graph2CNF_zero_eq_false G hE]
    have hvc : IsVertexCover G Finset.univ := fun u _ _ => Or.inl (Finset.mem_univ u)
    rw [(graph2CNF_xor_zero_eq_true_iff G Finset.univ).mpr hvc]
    simp
  · dsimp only [instancePromise]
    rw [Finset.disjoint_singleton_right]
    simp

lemma minVertexCover_pos_of_hasEdge {n τ : ℕ} (G : SimpleGraph (Fin n))
    (hE : GraphHasEdge G) (hτ : HasMinVertexCoverSize G τ) : 1 ≤ τ := by
  rcases hτ.1 with ⟨C, hCcard, hCvc⟩
  rcases hE with ⟨u, v, huv⟩
  have hne : C.Nonempty := by
    rcases hCvc u v huv with hu | hv
    · exact ⟨u, hu⟩
    · exact ⟨v, hv⟩
  have hpos : 0 < C.card := Finset.card_pos.mpr hne
  omega

lemma graph2CNF_exact_sep {n τ : ℕ} (G : SimpleGraph (Fin n))
    (hE : GraphHasEdge G) (hτ : HasMinVertexCoverSize G τ) :
    (instancePromise (graph2CNF G) (fun _ => false)).HasExactSep τ := by
  let z0 : BitVecN n := fun _ => false
  have hz0f : graph2CNF G z0 = false := graph2CNF_zero_eq_false G hE
  constructor
  · intro u hu v hv
    have hv_eq : v = z0 := Finset.mem_singleton.mp hv
    subst hv_eq
    have hfu : graph2CNF G u = true := by
      have hne : graph2CNF G u ≠ graph2CNF G z0 := (Finset.mem_filter.mp hu).2
      rw [hz0f] at hne
      exact Bool.eq_true_of_not_eq_false hne
    let B : Finset (Fin n) := disagreeSet u z0
    have hxor : xorSet z0 B = u := by
      funext i; unfold xorSet B disagreeSet z0
      cases hui : u i <;> simp [hui]
    have hvc : IsVertexCover G B :=
      (graph2CNF_xor_zero_eq_true_iff G B).mp (by rw [hxor]; exact hfu)
    exact hτ.2 B hvc
  · rcases hτ.1 with ⟨C, hCle, hCvc⟩
    have hCge : τ ≤ C.card := hτ.2 C hCvc
    have hCeq : C.card = τ := le_antisymm hCle hCge
    refine ⟨xorSet z0 C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, z0,
      Finset.mem_singleton_self z0, ?_⟩
    · rw [hz0f, (graph2CNF_xor_zero_eq_true_iff G C).mpr hCvc]; simp
    · unfold hammingDist
      have hdis : disagreeSet (xorSet z0 C) z0 = C := by
        ext i; unfold disagreeSet xorSet z0; by_cases hi : i ∈ C <;> simp [hi]
      rw [hdis, hCeq]

/-- **Disjoint-Edge Padding Lemma (`MainTheorem4Spec (4b-pad)`):**
    `HasVertexCover G m ↔ HasVertexCover (G ⊔ K_2) (m + 1)`. -/
theorem pad_disjoint_edge_vc_iff {n m : ℕ} (G : SimpleGraph (Fin n))
    (Gpad : SimpleGraph (Fin (n + 2)))
    (hadj : ∀ u v, Gpad.Adj u v ↔ padDisjointEdgeAdj G u v) :
    HasVertexCover G m ↔ HasVertexCover Gpad (m + 1) := by
  constructor
  · rintro ⟨C, hCcard, hCvc⟩
    let emb : Fin n ↪ Fin (n + 2) := ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    let wn : Fin (n + 2) := ⟨n, by omega⟩
    let C' : Finset (Fin (n + 2)) := insert wn (C.map emb)
    have hwn_not : wn ∉ C.map emb := by
      intro hmem
      rcases Finset.mem_map.mp hmem with ⟨i, _, hi⟩
      have : i.val = n := congrArg Fin.val hi
      omega
    refine ⟨C', ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hwn_not, Finset.card_map]; omega
    · intro u v huv
      rcases (hadj u v).mp huv with ⟨hu, hv, hG⟩ | ⟨hun, _⟩ | ⟨_, hvn⟩
      · rcases hCvc ⟨u.val, hu⟩ ⟨v.val, hv⟩ hG with huC | hvC
        · left
          refine Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨u.val, hu⟩, huC, ?_⟩)
          ext; rfl
        · right
          refine Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨v.val, hv⟩, hvC, ?_⟩)
          ext; rfl
      · left; have : u = wn := Fin.ext hun; rw [this]; exact Finset.mem_insert_self _ _
      · right; have : v = wn := Fin.ext hvn; rw [this]; exact Finset.mem_insert_self _ _
  · rintro ⟨C', hC'card, hC'vc⟩
    let wn : Fin (n + 2) := ⟨n, by omega⟩
    let wn1 : Fin (n + 2) := ⟨n + 1, by omega⟩
    have hedge : Gpad.Adj wn wn1 := (hadj wn wn1).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have hpick : ∃ x ∈ C', x = wn ∨ x = wn1 := by
      rcases hC'vc wn wn1 hedge with h1 | h2
      · exact ⟨wn, h1, Or.inl rfl⟩
      · exact ⟨wn1, h2, Or.inr rfl⟩
    rcases hpick with ⟨x, hxC', hxval⟩
    let C : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (⟨i.val, by omega⟩ : Fin (n + 2)) ∈ C')
    let emb : Fin n ↪ Fin (n + 2) := ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hsub : C.map emb ⊆ C'.erase x := by
      intro w hw
      rcases Finset.mem_map.mp hw with ⟨i, hiC, rfl⟩
      have hiC' : emb i ∈ C' := (Finset.mem_filter.mp hiC).2
      have hne : emb i ≠ x := by
        intro heq
        have hv : i.val = x.val := congrArg Fin.val heq
        rcases hxval with rfl | rfl <;> (simp only [wn, wn1] at hv; omega)
      exact Finset.mem_erase.mpr ⟨hne, hiC'⟩
    refine ⟨C, ?_, ?_⟩
    · have hc1 : C.card = (C.map emb).card := (Finset.card_map emb).symm
      have hc2 : (C.map emb).card ≤ (C'.erase x).card := Finset.card_le_card hsub
      have hc3 : (C'.erase x).card = C'.card - 1 := Finset.card_erase_of_mem hxC'
      omega
    · intro u v huv
      have hpad : Gpad.Adj ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ :=
        (hadj _ _).mpr (Or.inl ⟨u.isLt, v.isLt, huv⟩)
      rcases hC'vc _ _ hpad with hu | hv
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
      · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩

/-! ### 2. `k = 0` Triviality, Variable-`k` & Fixed-`k = 1` Complexity Jumps -/

lemma debateAchievesGap_mono {n R : ℕ} {Msg : Type} {P : PromisePair n} {k : ℕ} {γ : ℝ}
    {prot : DebateProtocol n Msg R} {Δ1 Δ2 : ℝ} (hle : Δ1 ≤ Δ2)
    (h : DebateAchievesGap P k γ prot Δ2) : DebateAchievesGap P k γ prot Δ1 := by
  rcases h with ⟨c, s, hc, hs, hcs⟩
  exact ⟨c, s, hc, hs, le_trans hle hcs⟩

lemma not_hasVertexCover_iff_le_minVC {n τ m : ℕ} (G : SimpleGraph (Fin n))
    (hτ : HasMinVertexCoverSize G τ) :
    ¬ HasVertexCover G m ↔ m + 1 ≤ τ := by
  constructor
  · intro hnot
    by_contra hlt
    have hle : τ ≤ m := by omega
    rcases hτ.1 with ⟨C, hCc, hCvc⟩
    exact hnot ⟨C, le_trans hCc hle, hCvc⟩
  · intro hle ⟨C, hCc, hCvc⟩
    have hge := hτ.2 C hCvc
    omega

/-- At `k = 0, γ = 0`, 1-query Debate achieves gap `1` and 1-query PVG achieves gap `1/2`
    by splitting probability mass `1/2 + 1/2` on any single edge `{u, v}` of `G`. -/
theorem graph2CNF_k0_triviality {n τ : ℕ} (G : SimpleGraph (Fin n))
    (hE : GraphHasEdge G) (hτ : HasMinVertexCoverSize G τ) :
    let z0 : BitVecN n := fun _ => false
    let P := instancePromise (graph2CNF G) z0
    (∃ prot : DebateProtocol n (BitVecN n) 1, prot.Valid P 1 ∧ DebateAchievesGap P 0 0 prot 1) ∧
    (∃ T : OracleTree n, T.Valid ∧ T.queryDepth ≤ 1 ∧ PVGAchievesGap P 0 0 T (1 / 2)) := by
  intro z0 P
  have hPV : P.Valid := graph2CNF_instancePromise_valid G hE
  have hτ1 : 1 ≤ τ := minVertexCover_pos_of_hasEdge G hE hτ
  have hsep : P.HasExactSep τ := graph2CNF_exact_sep G hE hτ
  constructor
  · obtain ⟨hprot, hgap⟩ := debate_1query_lower (k := 0) P 0 hPV hτ1 hsep.1 le_rfl zero_le_one
    have hval : max (0 : ℝ) (1 - (1 - 0) * (2 * ((0 : ℕ) : ℝ) / (τ : ℝ))) = 1 := by norm_num
    rw [hval] at hgap
    exact ⟨debate1QueryProt P 0, hprot, hgap⟩
  · rcases hE with ⟨u, v, huv⟩
    have hne : u ≠ v := G.ne_of_adj huv
    have hB : (sensitiveBlocks (graph2CNF G) z0).Nonempty :=
      sensitiveBlocks_nonempty_of_instancePromise_valid hPV
    let p : Fin n → ℝ := fun i => if i = u ∨ i = v then 1 / 2 else 0
    have hp_prob : IsProbDist p := by
      refine ⟨fun i => by dsimp [p]; split_ifs <;> norm_num, ?_⟩
      have hpair : ∑ i : Fin n, p i = ∑ i ∈ ({u, v} : Finset (Fin n)), p i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro i _ hi
        have hnot : ¬ (i = u ∨ i = v) := by
          intro h; apply hi; rcases h with rfl | rfl <;> simp
        simp [p, hnot]
      rw [hpair, Finset.sum_pair hne]
      simp [p]; norm_num
    have hpr : FBSPrimalFeasible p p := ⟨hp_prob, fun i => ⟨hp_prob.1 i, le_rfl⟩⟩
    obtain ⟨hTV, hTdep, hTgap⟩ := pvg_1query_realize (graph2CNF G) z0 hB 0 le_rfl zero_le_one p p hpr
    refine ⟨pvgVerifierOfPR z0 p p, hTV, hTdep, pvgAchievesGap_mono ?_ hTgap⟩
    unfold fbsPrimalObj
    have hkf0 : kyFanNorm 0 p = 0 := by
      unfold kyFanNorm
      have h0 : powersetLe 0 (Finset.univ : Finset (Fin n)) = {∅} := by
        ext S; simp [powersetLe]
      simp [h0]
    have hinf : (1 / 2 : ℝ) ≤ (sensitiveBlocks (graph2CNF G) z0).inf' hB
        (fun B => 0 * (∑ i ∈ B, p i) + (1 - 0) * trimSum 0 p B) := by
      refine Finset.le_inf' hB _ fun B hBm => ?_
      have htrim0 : trimSum 0 p B = ∑ i ∈ B, p i := by
        unfold trimSum
        have h0 : powersetLe 0 B = {∅} := by
          ext S; simp only [powersetLe, Finset.mem_filter, Finset.mem_powerset,
            Nat.le_zero, Finset.card_eq_zero, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ Finset.empty_subset B, h⟩⟩
        simp [h0]
      simp only [zero_mul, zero_add, sub_zero, one_mul, htrim0]
      have hvc : IsVertexCover G B := (mem_sensitiveBlocks_graph2CNF_iff G ⟨u, v, huv⟩ B).mp hBm
      rcases hvc u v huv with huB | hvB
      · have hle := Finset.single_le_sum (f := p) (fun i _ => hp_prob.1 i) huB
        simp only [p, true_or, ↓reduceIte] at hle
        exact hle
      · have hle := Finset.single_le_sum (f := p) (fun i _ => hp_prob.1 i) hvB
        simp only [p, or_true, ↓reduceIte] at hle
        exact hle
    linarith

/-- **Variable-`k` Feasibility & Fixed-`k = 1` Quantitative Combinatorial Equivalences:**
    Connects 1-query Debate and PVG thresholds directly to `¬ HasVertexCover G m`
    (yielding `coNP`-completeness externally via Karp 1972). -/
theorem graph2CNF_complexity_jumps {n τ : ℕ} (G : SimpleGraph (Fin n))
    (hE : GraphHasEdge G) (hτ : HasMinVertexCoverSize G τ) :
    let z0 : BitVecN n := fun _ => false
    let P := instancePromise (graph2CNF G) z0
    (∀ k : ℕ, 1 ≤ k →
      ((∃ (R : ℕ) (Msg : Type) (prot : DebateProtocol n Msg R) (Δ : ℝ),
          prot.Valid P 1 ∧ DebateAchievesGap P k 0 prot Δ ∧ 0 < Δ) ↔ ¬ HasVertexCover G (2 * k)) ∧
      ((∃ T : OracleTree n, ∃ Δ : ℝ,
          T.Valid ∧ T.queryDepth ≤ 1 ∧ PVGAchievesGap P k 0 T Δ ∧ 0 < Δ) ↔ ¬ HasVertexCover G (2 * k))) ∧
    (∀ t : ℕ, 3 ≤ t →
      ((∃ (R : ℕ) (Msg : Type) (prot : DebateProtocol n Msg R),
          prot.Valid P 1 ∧ DebateAchievesGap P 1 0 prot (1 - 2 / (t : ℝ))) ↔
        ¬ HasVertexCover G (t - 1))) := by
  intro z0 P
  have hPV : P.Valid := graph2CNF_instancePromise_valid G hE
  have hτ1 : 1 ≤ τ := minVertexCover_pos_of_hasEdge G hE hτ
  have hsep : P.HasExactSep τ := graph2CNF_exact_sep G hE hτ
  have hn : 0 < n := by rcases hE with ⟨u, _, _⟩; exact Nat.lt_of_le_of_lt (Nat.zero_le u.val) u.isLt
  constructor
  · intro k _hk1
    have hvc_iff : ¬ HasVertexCover G (2 * k) ↔ 2 * k + 1 ≤ τ :=
      not_hasVertexCover_iff_le_minVC G hτ
    have hdich := main_thm_1a_dichotomy (k := k) (graph2CNF G) z0 hn hPV hsep
    constructor
    · rw [hvc_iff]
      exact hdich.2.1
    · rw [hvc_iff]
      exact hdich.1
  · intro t ht3
    have hvc_iff : ¬ HasVertexCover G (t - 1) ↔ t ≤ τ := by
      have h := not_hasVertexCover_iff_le_minVC (m := t - 1) G hτ
      have hsub : t - 1 + 1 = t := by omega
      rwa [hsub] at h
    rw [hvc_iff]
    have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have hτpos : (0 : ℝ) < (τ : ℝ) := by exact_mod_cast hτ1
    constructor
    · rintro ⟨R, Msg, prot, hprot, hgap⟩
      have hup := debate_1query_upper (k := 1) P 0 hPV hτ1 hsep le_rfl zero_le_one prot _ hprot hgap
      have hpos : 0 < 1 - 2 / (t : ℝ) := by
        have ht3R : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht3
        have hlt : 2 / (t : ℝ) < 1 := by rw [div_lt_one htpos]; linarith
        linarith
      have hleR : 1 - 2 / (t : ℝ) ≤ 1 - 2 / (τ : ℝ) := by
        have hmax : max (0 : ℝ) (1 - (1 - 0) * (2 * ((1 : ℕ) : ℝ) / (τ : ℝ))) =
            max (0 : ℝ) (1 - 2 / (τ : ℝ)) := by norm_num
        rw [hmax] at hup
        rcases le_total (0 : ℝ) (1 - 2 / (τ : ℝ)) with h0 | h0
        · rwa [max_eq_right h0] at hup
        · rw [max_eq_left h0] at hup; linarith
      have hdiv : 2 / (τ : ℝ) ≤ 2 / (t : ℝ) := by linarith
      have hle_cast : (t : ℝ) ≤ (τ : ℝ) := by
        have h1 : 2 * (t : ℝ) ≤ 2 * (τ : ℝ) := by
          have := (div_le_div_iff₀ hτpos htpos).mp hdiv
          linarith
        linarith
      exact_mod_cast hle_cast
    · intro htτ
      obtain ⟨hprot, hgap⟩ := debate_1query_lower (k := 1) P 0 hPV hτ1 hsep.1 le_rfl zero_le_one
      refine ⟨1, BitVecN n, debate1QueryProt P 1, hprot, debateAchievesGap_mono ?_ hgap⟩
      refine le_trans ?_ (le_max_right _ _)
      have hcast : (t : ℝ) ≤ (τ : ℝ) := by exact_mod_cast htτ
      have hdiv : 2 / (τ : ℝ) ≤ 2 / (t : ℝ) := by
        rw [div_le_div_iff₀ hτpos htpos]; linarith
      have hsimp : 1 - (1 - 0) * (2 * ((1 : ℕ) : ℝ) / (τ : ℝ)) = 1 - 2 / (τ : ℝ) := by norm_num
      linarith

/-! ### 3. Bipartite König's Theorem (`τ = ν`) via Double-Hall & `MainTheorem4Spec (4b)` -/

def ordPair {n : ℕ} (u v : Fin n) : Fin n × Fin n :=
  if u < v then (u, v) else (v, u)

lemma ordPair_adj_lt {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n} (huv : G.Adj u v) :
    G.Adj (ordPair u v).1 (ordPair u v).2 ∧ (ordPair u v).1 < (ordPair u v).2 := by
  have hne : u ≠ v := G.ne_of_adj huv
  unfold ordPair
  split_ifs with hlt
  · exact ⟨huv, hlt⟩
  · exact ⟨G.symm.symm _ _ huv, lt_of_le_of_ne (not_lt.mp hlt) hne.symm⟩

lemma ordPair_disjoint_endpoints {n : ℕ} {u1 v1 u2 v2 : Fin n}
    (h1 : u1 ≠ u2) (h2 : u1 ≠ v2) (h3 : v1 ≠ u2) (h4 : v1 ≠ v2) :
    (ordPair u1 v1).1 ≠ (ordPair u2 v2).1 ∧
    (ordPair u1 v1).1 ≠ (ordPair u2 v2).2 ∧
    (ordPair u1 v1).2 ≠ (ordPair u2 v2).1 ∧
    (ordPair u1 v1).2 ≠ (ordPair u2 v2).2 := by
  unfold ordPair
  split_ifs <;> exact ⟨by assumption, by assumption, by assumption, by assumption⟩

/-- Weak duality `|M| ≤ |C|` for every matching `M` and vertex cover `C` of any simple graph. -/
lemma matching_card_le_vertexCover_card {n : ℕ} (G : SimpleGraph (Fin n))
    (M : Finset (Fin n × Fin n)) (hM : IsMatching G M)
    (C : Finset (Fin n)) (hC : IsVertexCover G C) :
    M.card ≤ C.card := by
  classical
  let f : Fin n × Fin n → Fin n := fun e => if e.1 ∈ C then e.1 else e.2
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro e he
    have hadj : G.Adj e.1 e.2 := (hM.1 e he).1
    dsimp only [f]
    split_ifs with h1
    · exact h1
    · rcases hC e.1 e.2 hadj with h | h
      · exact False.elim (h1 h)
      · exact h
  · intro e1 he1 e2 he2 hfeq
    by_contra hne
    obtain ⟨h11, h12, h21, h22⟩ := hM.2 e1 he1 e2 he2 hne
    dsimp only [f] at hfeq
    split_ifs at hfeq <;> first | exact h11 hfeq | exact h12 hfeq | exact h21 hfeq | exact h22 hfeq

/-- Half of double-Hall König: for any 2-coloring `col` and minimum vertex cover `C`,
    every vertex of `C ∩ L` matches injectively into `R \ C`. -/
lemma exists_left_cover_matching {n : ℕ} (G : SimpleGraph (Fin n))
    (col : Fin n → Bool) (hcol : ∀ u v : Fin n, G.Adj u v → col u ≠ col v)
    (C : Finset (Fin n)) (hCvc : IsVertexCover G C)
    (hCmin : ∀ C' : Finset (Fin n), IsVertexCover G C' → C.card ≤ C'.card) :
    let CL := C.filter (fun v => col v = false)
    let Rout := (Finset.univ.filter (fun v => col v = true)) \ C
    ∃ f : {v // v ∈ CL} → Fin n,
      Function.Injective f ∧ ∀ x : {v // v ∈ CL}, f x ∈ Rout ∧ G.Adj x.1 (f x) := by
  classical
  intro CL Rout
  let t : {v // v ∈ CL} → Finset (Fin n) := fun x => Rout.filter (fun y => G.Adj x.1 y)
  have hHall : ∀ A : Finset {v // v ∈ CL}, A.card ≤ (A.biUnion t).card := by
    intro A
    let A' : Finset (Fin n) := A.image Subtype.val
    let N : Finset (Fin n) := A.biUnion t
    have hA'card : A'.card = A.card := Finset.card_image_of_injective A Subtype.val_injective
    have hA'sub : A' ⊆ C := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      exact (Finset.mem_filter.mp a.2).1
    have hA'col : ∀ x ∈ A', col x = false := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      exact (Finset.mem_filter.mp a.2).2
    let C' : Finset (Fin n) := (C \ A') ∪ N
    have hdir : ∀ a b : Fin n, G.Adj a b → col a = false → col b = true → a ∈ C' ∨ b ∈ C' := by
      intro a b hab ha hb
      by_cases hbC : b ∈ C
      · right
        have hbnotA : b ∉ A' := fun h => by have := hA'col b h; rw [hb] at this; exact Bool.noConfusion this
        exact Finset.mem_union_left N (Finset.mem_sdiff.mpr ⟨hbC, hbnotA⟩)
      · have haC : a ∈ C := by
          rcases hCvc a b hab with h | h
          · exact h
          · exact False.elim (hbC h)
        by_cases haA : a ∈ A'
        · right
          rcases Finset.mem_image.mp haA with ⟨x, hxA, hxa⟩
          have hbRout : b ∈ Rout := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩, hbC⟩
          have hbN : b ∈ N := Finset.mem_biUnion.mpr ⟨x, hxA, Finset.mem_filter.mpr ⟨hbRout, hxa.symm ▸ hab⟩⟩
          exact Finset.mem_union_right (C \ A') hbN
        · left
          exact Finset.mem_union_left N (Finset.mem_sdiff.mpr ⟨haC, haA⟩)
    have hC'vc : IsVertexCover G C' := by
      intro u v huv
      have hne := hcol u v huv
      cases hu : col u <;> cases hv : col v
      · exact False.elim (hne (by rw [hu, hv]))
      · exact hdir u v huv hu hv
      · exact (hdir v u (G.symm.symm _ _ huv) hv hu).symm
      · exact False.elim (hne (by rw [hu, hv]))
    have hmin := hCmin C' hC'vc
    have hcardC' : C'.card ≤ (C \ A').card + N.card := Finset.card_union_le (C \ A') N
    have hsdiff := Finset.card_sdiff_add_card_eq_card hA'sub
    change A.card ≤ N.card
    omega
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  exact ⟨f, hfinj, fun x => Finset.mem_filter.mp (hfmem x)⟩

/-- **Bipartite König's Theorem (`FoundationSpec` Part 2):**
    For every bipartite finite simple graph `G`, minimum vertex cover equals maximum matching (`τ = ν`). -/
theorem bipartite_konig_eq (n τ ν : ℕ) (G : SimpleGraph (Fin n))
    (hbip : IsBipartite G) (hτ : HasMinVertexCoverSize G τ) (hν : HasMaxMatchingSize G ν) :
    τ = ν := by
  classical
  rcases hbip with ⟨col, hcol⟩
  rcases hτ.1 with ⟨C, hCle, hCvc⟩
  have hCeq : C.card = τ := le_antisymm hCle (hτ.2 C hCvc)
  rcases hν.1 with ⟨M0, hM0, hM0c⟩
  have hν_le_τ : ν ≤ τ := by
    rw [← hM0c, ← hCeq]
    exact matching_card_le_vertexCover_card G M0 hM0 C hCvc
  have hCmin : ∀ C' : Finset (Fin n), IsVertexCover G C' → C.card ≤ C'.card := by
    intro C' hC'vc; rw [hCeq]; exact hτ.2 C' hC'vc
  have hcol_flip : ∀ u v : Fin n, G.Adj u v → (!col u) ≠ (!col v) := fun u v huv heq =>
    hcol u v huv (by cases hu : col u <;> cases hv : col v <;> simp_all)
  set CL := C.filter (fun v => col v = false)
  set Rout := (Finset.univ.filter (fun v => col v = true)) \ C
  set CR := C.filter (fun v => (!col v) = false)
  set Lout := (Finset.univ.filter (fun v => (!col v) = true)) \ C
  obtain ⟨fL, hfLinj, hfLprop⟩ := exists_left_cover_matching G col hcol C hCvc hCmin
  obtain ⟨fR, hfRinj, hfRprop⟩ := exists_left_cover_matching G (fun v => !col v) hcol_flip C hCvc hCmin
  let M1 : Finset (Fin n × Fin n) := Finset.univ.image (fun x : {v // v ∈ CL} => ordPair x.1 (fL x))
  let M2 : Finset (Fin n × Fin n) := Finset.univ.image (fun y : {v // v ∈ CR} => ordPair y.1 (fR y))
  have hCL_col : ∀ x : {v // v ∈ CL}, col x.1 = false ∧ x.1 ∈ C := fun x =>
    ⟨(Finset.mem_filter.mp x.2).2, (Finset.mem_filter.mp x.2).1⟩
  have hfL_col : ∀ x : {v // v ∈ CL}, col (fL x) = true ∧ fL x ∉ C := fun x => by
    rcases Finset.mem_sdiff.mp (hfLprop x).1 with ⟨h1, h2⟩
    exact ⟨(Finset.mem_filter.mp h1).2, h2⟩
  have hCR_col : ∀ y : {v // v ∈ CR}, col y.1 = true ∧ y.1 ∈ C := fun y => by
    have h1 := (Finset.mem_filter.mp y.2).2
    have h2 := (Finset.mem_filter.mp y.2).1
    exact ⟨by cases h : col y.1 <;> simp_all, h2⟩
  have hfR_col : ∀ y : {v // v ∈ CR}, col (fR y) = false ∧ fR y ∉ C := fun y => by
    rcases Finset.mem_sdiff.mp (hfRprop y).1 with ⟨h1, h2⟩
    have hc := (Finset.mem_filter.mp h1).2
    exact ⟨by cases h : col (fR y) <;> simp_all, h2⟩
  have hM1_inj : Function.Injective (fun x : {v // v ∈ CL} => ordPair x.1 (fL x)) := by
    intro x1 x2 heq
    have hcol1 := (hCL_col x1).1; have hcol2 := (hCL_col x2).1
    have hf1 := (hfL_col x1).1; have hf2 := (hfL_col x2).1
    have hx : x1.1 = x2.1 := by
      dsimp only [ordPair] at heq
      split_ifs at heq with h1 h2
      · exact (Prod.mk.inj heq).1
      · have h := (Prod.mk.inj heq).1; rw [h] at hcol1; rw [hcol1] at hf2; exact Bool.noConfusion hf2
      · have h := (Prod.mk.inj heq).1; rw [h] at hf1; rw [hf1] at hcol2; exact Bool.noConfusion hcol2
      · exact (Prod.mk.inj heq).2
    exact Subtype.ext hx
  have hM2_inj : Function.Injective (fun y : {v // v ∈ CR} => ordPair y.1 (fR y)) := by
    intro y1 y2 heq
    have hcol1 := (hCR_col y1).1; have hcol2 := (hCR_col y2).1
    have hf1 := (hfR_col y1).1; have hf2 := (hfR_col y2).1
    have hy : y1.1 = y2.1 := by
      dsimp only [ordPair] at heq
      split_ifs at heq with h1 h2
      · exact (Prod.mk.inj heq).1
      · have h := (Prod.mk.inj heq).1; rw [h] at hcol1; rw [hcol1] at hf2; exact Bool.noConfusion hf2
      · have h := (Prod.mk.inj heq).1; rw [h] at hf1; rw [hf1] at hcol2; exact Bool.noConfusion hcol2
      · exact (Prod.mk.inj heq).2
    exact Subtype.ext hy
  have hdisj12 : Disjoint M1 M2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨y, _, hy⟩
    have h1 : x.1 ≠ y.1 := fun h => by
      have := (hCL_col x).1; rw [h, (hCR_col y).1] at this; exact Bool.noConfusion this
    have h2 : x.1 ≠ fR y := fun h => (hfR_col y).2 (h ▸ (hCL_col x).2)
    have h3 : fL x ≠ y.1 := fun h => (hfL_col x).2 (h ▸ (hCR_col y).2)
    have h4 : fL x ≠ fR y := fun h => by
      have := (hfL_col x).1; rw [h, (hfR_col y).1] at this; exact Bool.noConfusion this
    exact (ordPair_disjoint_endpoints h1 h2 h3 h4).1 (congrArg Prod.fst hy.symm)
  have hM_match : IsMatching G (M1 ∪ M2) := by
    constructor
    · intro e he
      rcases Finset.mem_union.mp he with he1 | he2
      · rcases Finset.mem_image.mp he1 with ⟨x, _, rfl⟩
        exact ordPair_adj_lt G (hfLprop x).2
      · rcases Finset.mem_image.mp he2 with ⟨y, _, rfl⟩
        exact ordPair_adj_lt G (hfRprop y).2
    · intro e1 he1 e2 he2 hne
      rcases Finset.mem_union.mp he1 with h1 | h1 <;> rcases Finset.mem_union.mp he2 with h2 | h2
      · rcases Finset.mem_image.mp h1 with ⟨x1, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨x2, _, rfl⟩
        have hxne : x1 ≠ x2 := fun h => hne (h ▸ rfl)
        have h11 : x1.1 ≠ x2.1 := fun h => hxne (Subtype.ext h)
        have h12 : x1.1 ≠ fL x2 := fun h => (hfL_col x2).2 (h ▸ (hCL_col x1).2)
        have h21 : fL x1 ≠ x2.1 := fun h => (hfL_col x1).2 (h ▸ (hCL_col x2).2)
        have h22 : fL x1 ≠ fL x2 := fun h => hxne (hfLinj h)
        exact ordPair_disjoint_endpoints h11 h12 h21 h22
      · rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨y, _, rfl⟩
        have h11 : x.1 ≠ y.1 := fun h => by
          have := (hCL_col x).1; rw [h, (hCR_col y).1] at this; exact Bool.noConfusion this
        have h12 : x.1 ≠ fR y := fun h => (hfR_col y).2 (h ▸ (hCL_col x).2)
        have h21 : fL x ≠ y.1 := fun h => (hfL_col x).2 (h ▸ (hCR_col y).2)
        have h22 : fL x ≠ fR y := fun h => by
          have := (hfL_col x).1; rw [h, (hfR_col y).1] at this; exact Bool.noConfusion this
        exact ordPair_disjoint_endpoints h11 h12 h21 h22
      · rcases Finset.mem_image.mp h1 with ⟨y, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨x, _, rfl⟩
        have h11 : y.1 ≠ x.1 := fun h => by
          have := (hCR_col y).1; rw [h, (hCL_col x).1] at this; exact Bool.noConfusion this
        have h12 : y.1 ≠ fL x := fun h => (hfL_col x).2 (h ▸ (hCR_col y).2)
        have h21 : fR y ≠ x.1 := fun h => (hfR_col y).2 (h ▸ (hCL_col x).2)
        have h22 : fR y ≠ fL x := fun h => by
          have := (hfR_col y).1; rw [h, (hfL_col x).1] at this; exact Bool.noConfusion this
        exact ordPair_disjoint_endpoints h11 h12 h21 h22
      · rcases Finset.mem_image.mp h1 with ⟨y1, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨y2, _, rfl⟩
        have hyne : y1 ≠ y2 := fun h => hne (h ▸ rfl)
        have h11 : y1.1 ≠ y2.1 := fun h => hyne (Subtype.ext h)
        have h12 : y1.1 ≠ fR y2 := fun h => (hfR_col y2).2 (h ▸ (hCR_col y1).2)
        have h21 : fR y1 ≠ y2.1 := fun h => (hfR_col y1).2 (h ▸ (hCR_col y2).2)
        have h22 : fR y1 ≠ fR y2 := fun h => hyne (hfRinj h)
        exact ordPair_disjoint_endpoints h11 h12 h21 h22
  have hMcard : (M1 ∪ M2).card = τ := by
    rw [Finset.card_union_of_disjoint hdisj12, Finset.card_image_of_injective _ hM1_inj,
      Finset.card_image_of_injective _ hM2_inj, Finset.card_univ, Finset.card_univ,
      Fintype.card_coe, Fintype.card_coe]
    have hCR_eq : CR = C.filter (fun v => ¬ col v = false) := by
      ext v; simp only [CR, Finset.mem_filter]; cases col v <;> simp
    rw [hCR_eq, Finset.card_filter_add_card_filter_not, hCeq]
  have hτ_le_ν : τ ≤ ν := hMcard ▸ hν.2 (M1 ∪ M2) hM_match
  exact le_antisymm hτ_le_ν hν_le_τ

/-- Complete `MainTheorem4Spec (4b)` assembly. -/
theorem main_thm_4b :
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
      (HasVertexCover G m ↔ HasVertexCover Gpad (m + 1))) := by
  refine ⟨fun n τ G hE hτ => ?_, fun _ _ G Gpad hadj => pad_disjoint_edge_vc_iff G Gpad hadj⟩
  have hτ1 : 1 ≤ τ := minVertexCover_pos_of_hasEdge G hE hτ
  have hPV : (instancePromise (graph2CNF G) (fun _ => false)).Valid := graph2CNF_instancePromise_valid G hE
  have hsep : (instancePromise (graph2CNF G) (fun _ => false)).HasExactSep τ := graph2CNF_exact_sep G hE hτ
  obtain ⟨hk0Deb, hk0PVG⟩ := graph2CNF_k0_triviality G hE hτ
  obtain ⟨hvar, hfix⟩ := graph2CNF_complexity_jumps G hE hτ
  refine ⟨hτ1, hPV, hsep, mem_sensitiveBlocks_graph2CNF_iff G hE, hk0Deb, hk0PVG, hvar, hfix, ?_⟩
  intro ν hbip hν
  have heq : τ = ν := bipartite_konig_eq n τ ν G hbip hτ hν
  refine ⟨heq ▸ hτ1, heq, fun k γ hγ0 hγ1 => ?_⟩
  subst heq
  exact main_thm_1b_debate (instancePromise (graph2CNF G) (fun _ => false)) γ hPV hτ1 hsep hγ0 hγ1

end FaultTolerantOversight
