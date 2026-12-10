import FaultTolerantOversight.Statement
import FaultTolerantOversight.KyFanLP
import FaultTolerantOversight.MinimaxCore
import FaultTolerantOversight.HubSeparation
import FaultTolerantOversight.SycophancyPhase
import FaultTolerantOversight.SycophancyK2
import FaultTolerantOversight.CondorcetBreadth
import FaultTolerantOversight.FTDQC
import FaultTolerantOversight.GraphComplexity
import FaultTolerantOversight.NonVacuity
import FaultTolerantOversight.Master

/-!
# FaultTolerantOversight

Thin zero-declaration root barrel importing all 11 acyclic Lean 4.36.0 modules for
*Fault-Tolerant Scalable Oversight: Exact Minimax Thresholds, Sycophancy Phase Transitions,
and Complexity Boundaries in Prover-Verifier and Debate Games* (`FT-OVERSIGHT`).
All proof-free definitions and top-level `: Prop` specifications live in
`FaultTolerantOversight/Statement.lean`, and all top-level proofs are assembled in
`FaultTolerantOversight/Master.lean` (`faultTolerantOversightMasterSpec`).
-/
