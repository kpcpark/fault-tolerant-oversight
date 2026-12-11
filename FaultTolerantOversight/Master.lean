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
public import FaultTolerantOversight.NonVacuity

/-!
# Fault-Tolerant Scalable Oversight (`FT-OVERSIGHT`)
## Module 10: Thin Master Assembly (`FaultTolerantOversight/Master.lean`)

Thin master assembly discharging every top-level `: Prop` specification exported by
`FaultTolerantOversight/Statement.lean` verbatim from Modules 0–9 with zero `sorry`,
zero custom `axiom`, and zero `native_decide`:

1. `foundationSpec : FoundationSpec` — Classical and canonical-anchor baselines: `k = 0` recovery
   of fractional block sensitivity duality (`1 / fbs_z(f)`) and bipartite König duality `τ(G) = ν(G)`.
2. `mainTheorem1Spec : MainTheorem1Spec` — Judge-unaware unknown-`S` regime: universal coupling
   impossibility (`d ≤ 2k`), feasibility dichotomy (arbitrary `R, Msg`) and uniform floor
   `(d - 2k) / n`, exact 1-query Debate minimax (`max(γ, 1 - (1 - γ) 2k / d)` with symmetric
   abstention `c_abs = 1/2`), exact 1-query PVG `fbs_k` weak & strong Farkas duality, monotone
   3-CNF Hub separation (`VoSA`, `VoD`), and adaptive multi-query PVG lower bound `≤ min(1, q / m)`.
3. `mainTheorem2Spec : MainTheorem2Spec` — Judge-aware known-`S` regime: dominance and two-sided
   `Sym(S)` reductions, exact 4-region sycophancy phase diagram under `q_eff = min q |D|` (including
   universal Braess paradox and discontinuous EOM truthfulness snap-back at `q ≥ 2k + 1`), universal
   `q = 1` Braess floor `L_ext`, general-`k` block-module `{0, k}` & `k = 1` Bang-Bang saddles,
   universal `k ≥ 2` Anti-Bang-Bang reversal, and exact `k = 2` 3-subregime rational equilibrium
   with universal mandatory support extinction / re-entry (`d ≥ 5, γ ∈ (0, 1)`).
4. `mainTheorem3Spec : MainTheorem3Spec` — Hypergeometric Condorcet identities (Parity Plateau &
   Condorcet Step), binomial-unimodality likelihood ratio, universal adaptive breadth optimality
   (with distinct-coordinate strict dominance over repeated-leaf protocols for odd `3 ≤ q ≤ 2k + 1,
   γ < 1`), escalation parity-plateau breaking, 2-round deterministic 0-error `FT-DQC` circuit
   protocol with fixed raw-bitstring concatenation `concat4Bits` (`≤ 2k + 1` oracle queries,
   `≤ 2(clog₂ s + 5) + (2k + 1)(clog₂ n + 2)` transcript queries), and matching adaptive
   deterministic lower bound `q ≥ 2k + 1`.
5. `mainTheorem4Spec : MainTheorem4Spec` — Exact Ky-Fan and Trimmed-Sum variational identities,
   `O(Mn)` lifted LP equivalence, and `GraphHasEdge`-guarded monotone 2-CNF exact combinatorial
   equivalences with `¬ HasVertexCover` (arbitrary `R, Msg`, variable-`k`, fixed-`k = 1`,
   disjoint-edge padding `G ⊔ K_2`) and bipartite König duality `τ = ν` (yielding `coNP`-completeness
   externally via Karp 1972 and `P` tractability via Hopcroft–Karp 1973).
6. `nonVacuitySpec : NonVacuitySpec` — Concrete kernel-verified witnesses (`NV1`–`NV5`) across all
   four headline theorems.
7. `faultTolerantOversightMasterSpec : FaultTolerantOversightMasterSpec` — Master conjunction of all six specifications.
-/

@[expose] public section

namespace FaultTolerantOversight

/-- Classical and canonical-anchor baseline specification (`FoundationSpec`). -/
theorem foundationSpec : FoundationSpec := by
  have hkonig : ∀ (n τ ν : ℕ) (G : SimpleGraph (Fin n)),
      IsBipartite G → HasMinVertexCoverSize G τ → HasMaxMatchingSize G ν → τ = ν :=
    bipartite_konig_eq
  exact ⟨fun _ hn B_fam hB γ hγ0 hγ1 => fbs_k0_recovery hn B_fam hB γ hγ0 hγ1, hkonig⟩

/-- **Main Theorem 1**: Judge-unaware unknown-`S` impossibility, feasibility dichotomy,
    exact 1-query Debate minimax, 1-query PVG `fbs_k` Farkas duality, Hub separation, and
    adaptive multi-query PVG lower bound. -/
theorem mainTheorem1Spec : MainTheorem1Spec :=
  ⟨fun _ _ _ _ _ P prot Δ hP hsep hprot hgap =>
     debate_impossibility_le_2k P prot Δ hP hsep hprot hgap,
   fun _ _ _ P T Δ hP hsep hTV hTdep hgap =>
     pvg_impossibility_le_2k P T Δ hP hsep hTV hTdep hgap,
   fun _ _ _ f z hn hV hsep =>
     main_thm_1a_dichotomy f z hn hV hsep,
   fun _ _ _ P γ hP hd1 hsep hγ0 hγ1 =>
     main_thm_1b_debate P γ hP hd1 hsep hγ0 hγ1,
   fun _ _ hn f z γ hB hγ0 hγ1 =>
     main_thm_1b_pvg hn f z γ hB hγ0 hγ1,
   main_thm_1c_hub.1,
   main_thm_1c_hub.2⟩

/-- **Main Theorem 2**: Judge-aware known-`S` dominance & `Sym(S)` reductions, 4-region phase
    diagram under `q_eff = min q |D|`, `q = 1` Braess floor `L_ext`, `k = 1` Bang-Bang saddle,
    `k ≥ 2` Anti-Bang-Bang reversal, and exact `k = 2` 3-subregime equilibrium. -/
theorem mainTheorem2Spec : MainTheorem2Spec :=
  ⟨main_thm_2ab_sycophancy_phase.1,
   main_thm_2ab_sycophancy_phase.2.1,
   main_thm_2ab_sycophancy_phase.2.2.1,
   main_thm_2ab_sycophancy_phase.2.2.2.1,
   main_thm_2ab_sycophancy_phase.2.2.2.2.1,
   main_thm_2ab_sycophancy_phase.2.2.2.2.2.1,
   main_thm_2ab_sycophancy_phase.2.2.2.2.2.2,
   main_thm_2c_sycophancy_k2.1,
   main_thm_2c_sycophancy_k2.2⟩

/-- **Main Theorem 3**: Hypergeometric Condorcet identities, universal breadth optimality,
    escalation parity-plateau breaking, 2-round deterministic 0-error `FT-DQC` circuit protocol,
    and matching deterministic oracle-query lower bound `q ≥ 2k + 1`. -/
theorem mainTheorem3Spec : MainTheorem3Spec :=
  ⟨main_thm_3a.1,
   main_thm_3a.2.1,
   main_thm_3a.2.2.1,
   main_thm_3a.2.2.2.1,
   main_thm_3a.2.2.2.2.1,
   main_thm_3a.2.2.2.2.2.1,
   main_thm_3a.2.2.2.2.2.2,
   main_thm_3b.1,
   main_thm_3b.2⟩

/-- **Main Theorem 4**: Variational Ky-Fan / Trimmed-Sum identities, exact `O(Mn)` lifted LP
    equivalence, and `GraphHasEdge`-guarded monotone 2-CNF graph complexity dichotomy. -/
theorem mainTheorem4Spec : MainTheorem4Spec :=
  ⟨fun _ k r B hr =>
     ⟨fun _ _ hτ hs hdom => kyFanNorm_le_variational hτ hs hdom,
      kyFanNorm_variational_attained k r hr,
      fun _ _ hσ hη => variational_le_trimSum hσ hη,
      trimSum_variational_attained k r B hr⟩,
   fun _ _ B_fam hB γ hn hγ0 hγ1 =>
     lifted_fbs_lp_equiv B_fam hB γ hn hγ0 hγ1,
   main_thm_4b.1,
   main_thm_4b.2⟩

/-- Concrete kernel-verified non-vacuity witnesses (`NV1`–`NV5`) across all four main theorems. -/
theorem nonVacuitySpec : NonVacuitySpec :=
  non_vacuity_all

/-- **Fault-Tolerant Oversight Master Specification**: conjunction of all six verified `FT-OVERSIGHT` specs. -/
theorem faultTolerantOversightMasterSpec : FaultTolerantOversightMasterSpec :=
  ⟨foundationSpec, mainTheorem1Spec, mainTheorem2Spec, mainTheorem3Spec,
   mainTheorem4Spec, nonVacuitySpec⟩

end FaultTolerantOversight
