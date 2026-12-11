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
public import FaultTolerantOversight.Master

/-!
# FaultTolerantOversight

Thin zero-declaration root barrel importing all 11 acyclic Lean 4.36.0 modules for
*Fault-Tolerant Scalable Oversight: Exact Minimax Thresholds, Sycophancy Phase Transitions,
and Complexity Boundaries in Prover-Verifier and Debate Games* (`FT-OVERSIGHT`).
All proof-free definitions and top-level `: Prop` specifications live in
`FaultTolerantOversight/Statement.lean`, and all top-level proofs are assembled in
`FaultTolerantOversight/Master.lean` (`faultTolerantOversightMasterSpec`).
-/
