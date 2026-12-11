module

public import Lean
public import FaultTolerantOversight

/-!
Fail-closed `.olean` isolation, dual-tier axiom/computability, compiler-override, and
specification-lock audit for `FaultTolerantOversight` (Lean 4.36.0 + Mathlib4 v4.36.0).

0. **Tier 0 — `FaultTolerantOversight.Statement` `.olean` isolation check:**
   imports `FaultTolerantOversight.Statement` independently via `Lean.importModules`
   (`trustLevel := 0, loadExts := false`) and asserts:
   (a) every direct import begins with `Init`, `Std`, or `Mathlib`, and the transitive
       `header.moduleNames` contains zero other `FaultTolerantOversight.*` modules;
   (b) zero non-internal user `ConstantInfo.thmInfo` and zero `ConstantInfo.axiomInfo`
       among `FaultTolerantOversight.Statement`'s own `modData.constNames` (filtering Lean 4
       compiler-auxiliary lemmas via `isCompilerAuxName`).
1. **Compile-time specification locks (`StatementLocks`):** confirm definitional equality
   between the proved master & sub-specification theorems in `FaultTolerantOversight/Master.lean`
   and every top-level `: Prop` specification in `FaultTolerantOversight/Statement.lean`.
2. **Tier 1a — Computable model, tree, and combinatorial definitions (`!isNoncomputable &&
   !isUnsafe`, standard `{propext, Classical.choice, Quot.sound}`):** covers 31 exported
   computable definitions whose Mathlib `ℝ`/`Finset` proof terms touch `Classical.choice`.
3. **Tier 1b — Choice-free computable definitions (`!isNoncomputable && !isUnsafe`, strictly
   `{propext, Quot.sound}` — zero `Classical.choice`):** covers 29 exported value-returning
   computable definitions (`18` with empty axiom list `[]`, `7` with `[propext]`, `4` with
   `[propext, Quot.sound]`), including `runTranscript`, `hubCNF`, `evalCircuit`, `BitQueryTree`,
   `concat4Bits`, `decodeBits`, `readNatBits`, `encodeFTDQCResp1/0`, `ftdqcCheckGate`, and
   `maj7Circuit`. Together Tiers 1a + 1b audit 60 computable definitions.
4. **Tier 2 — Principal theorems (`!isUnsafe`, `{propext, Classical.choice, Quot.sound}`):**
   78 headline and principal theorems spanning all 10 proof modules.
5. **Tier 3 — Fail-closed compiler-override & `unsafe` source guard:**
   scans `FaultTolerantOversight.lean` and all 11 `.lean` files in `FaultTolerantOversight/`
   (12 total) after stripping nested block/line comments, string literals, raw strings, and char
   literals (keeping `«...»` guillemets atomic), failing closed if any `unsafe`, `implemented_by`,
   `csimp`, or attribute `implemented_by`/`extern`/`csimp` appears.
-/

section StatementLocks

example : FaultTolerantOversight.FaultTolerantOversightMasterSpec :=
  FaultTolerantOversight.faultTolerantOversightMasterSpec

example : FaultTolerantOversight.FoundationSpec :=
  FaultTolerantOversight.foundationSpec

example : FaultTolerantOversight.MainTheorem1Spec :=
  FaultTolerantOversight.mainTheorem1Spec

example : FaultTolerantOversight.MainTheorem2Spec :=
  FaultTolerantOversight.mainTheorem2Spec

example : FaultTolerantOversight.MainTheorem3Spec :=
  FaultTolerantOversight.mainTheorem3Spec

example : FaultTolerantOversight.MainTheorem4Spec :=
  FaultTolerantOversight.mainTheorem4Spec

example : FaultTolerantOversight.NonVacuitySpec :=
  FaultTolerantOversight.nonVacuitySpec

end StatementLocks

meta section

namespace AuditHelpers

def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\''

/-- Compiler-auxiliary name classifier (recursive component & `.isInternalDetail` check). -/
def hasInternalComponent : Lean.Name → Bool
  | .anonymous => false
  | .num _ _ => true
  | n@(.str p _) => n.isInternalDetail || hasInternalComponent p

def isCompilerAuxName (declName : Lean.Name) : Bool :=
  if Lean.isPrivateName declName then
    match Lean.privateToUserName? declName with
    | some u => hasInternalComponent u
    | none => true
  else
    hasInternalComponent declName

def isAllowedStmtImport (m : Lean.Name) : Bool :=
  let s := m.toString
  s == "Init" || s.startsWith "Init." ||
  s == "Std" || s.startsWith "Std." ||
  s == "Mathlib" || s.startsWith "Mathlib."

def isOwnPkgModule (m : Lean.Name) : Bool :=
  let s := m.toString
  s == "FaultTolerantOversight" || s.startsWith "FaultTolerantOversight."

/-- Strip Lean line comments (`--`), nested block comments (`/- ... -/`), raw strings
    (`r#*"..."#*`), string literals (`"..."`), and char literals, keeping guillemet
    identifiers (`«...»`) atomic and preserving token boundaries with spaces. -/
def stripLeanCommentsAndStrings (src : String) : String := Id.run do
  let cs := src.toList.toArray
  let n := cs.size
  let mut out : Array Char := Array.mkEmpty n
  let mut i : Nat := 0
  let mut blockDepth : Nat := 0
  let mut inLine : Bool := false
  while i < n do
    let c := cs[i]!
    let next? : Option Char := if i + 1 < n then some cs[i + 1]! else none
    if inLine then
      if c == '\n' then
        inLine := false
        out := out.push '\n'
      else
        out := out.push ' '
      i := i + 1
    else if blockDepth > 0 then
      if c == '/' && next? == some '-' then
        blockDepth := blockDepth + 1
        out := out.push ' '; out := out.push ' '
        i := i + 2
      else if c == '-' && next? == some '/' then
        blockDepth := blockDepth - 1
        out := out.push ' '; out := out.push ' '
        i := i + 2
      else
        out := out.push (if c == '\n' then '\n' else ' ')
        i := i + 1
    else if c == '-' && next? == some '-' then
      inLine := true
      out := out.push ' '; out := out.push ' '
      i := i + 2
    else if c == '/' && next? == some '-' then
      blockDepth := 1
      out := out.push ' '; out := out.push ' '
      i := i + 2
    else if c == '«' then
      out := out.push c
      i := i + 1
      while i < n && cs[i]! != '»' do
        out := out.push cs[i]!
        i := i + 1
      if i < n then
        out := out.push '»'
        i := i + 1
    else if c == 'r' && (i == 0 || !isIdentChar cs[i - 1]!) then
      let mut j := i + 1
      while j < n && cs[j]! == '#' do
        j := j + 1
      if j < n && cs[j]! == '"' then
        let hashes := j - (i + 1)
        let mut k := j + 1
        let mut done := false
        while k < n && !done do
          if cs[k]! == '"' && k + hashes < n then
            let mut ok := true
            for h in [1:hashes + 1] do
              if cs[k + h]! != '#' then ok := false
            if ok then
              k := k + hashes + 1
              done := true
            else
              k := k + 1
          else
            k := k + 1
        for p in [i:k] do
          out := out.push (if cs[p]! == '\n' then '\n' else ' ')
        i := k
      else
        out := out.push c
        i := i + 1
    else if c == '"' then
      out := out.push ' '
      i := i + 1
      let mut closed := false
      while i < n && !closed do
        let ch := cs[i]!
        if ch == '\\' && i + 1 < n then
          out := out.push ' '; out := out.push ' '
          i := i + 2
        else if ch == '"' then
          out := out.push ' '
          i := i + 1
          closed := true
        else
          out := out.push (if ch == '\n' then '\n' else ' ')
          i := i + 1
    else if c == '\'' && (i == 0 || !isIdentChar cs[i - 1]!) &&
        i + 3 < n && cs[i + 1]! == '\\' && cs[i + 3]! == '\'' then
      out := out.push ' '; out := out.push ' '; out := out.push ' '; out := out.push ' '
      i := i + 4
    else if c == '\'' && (i == 0 || !isIdentChar cs[i - 1]!) &&
        i + 2 < n && cs[i + 1]! != '\'' && cs[i + 2]! == '\'' then
      out := out.push ' '; out := out.push ' '; out := out.push ' '
      i := i + 3
    else
      out := out.push c
      i := i + 1
  return String.ofList out.toList

def extractIdentTokens (s : String) : Array String := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let mut toks : Array String := #[]
  let mut i : Nat := 0
  while i < n do
    if cs[i]! == '«' then
      let mut j := i + 1
      let mut buf : Array Char := #[]
      while j < n && cs[j]! != '»' do
        buf := buf.push cs[j]!
        j := j + 1
      toks := toks.push (String.ofList buf.toList)
      i := if j < n then j + 1 else j
    else if isIdentChar cs[i]! then
      let mut j := i
      let mut buf : Array Char := #[]
      while j < n && isIdentChar cs[j]! do
        buf := buf.push cs[j]!
        j := j + 1
      toks := toks.push (String.ofList buf.toList)
      i := j
    else
      i := i + 1
  return toks

def extractAttrBlocks (s : String) : Array String := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let kw := "attribute".toList.toArray
  let mut blocks : Array String := #[]
  let mut i : Nat := 0
  while i < n do
    let isAtBracket := cs[i]! == '@' && i + 1 < n && cs[i + 1]! == '['
    let prevNonIdent := i == 0 || !isIdentChar cs[i - 1]!
    let mut isAttrKw := false
    if prevNonIdent && i + kw.size < n then
      isAttrKw := true
      for k in [0:kw.size] do
        if cs[i + k]! != kw[k]! then
          isAttrKw := false
      if isAttrKw && isIdentChar cs[i + kw.size]! then
        isAttrKw := false
    if isAtBracket then
      let mut j := i + 2
      let mut depth : Nat := 1
      let mut buf : Array Char := #[]
      while j < n && depth > 0 do
        let ch := cs[j]!
        if ch == '[' then depth := depth + 1
        else if ch == ']' then depth := depth - 1
        if depth > 0 then buf := buf.push ch
        j := j + 1
      blocks := blocks.push (String.ofList buf.toList)
      i := j
    else if isAttrKw then
      let mut j := i + kw.size
      while j < n && cs[j]!.isWhitespace do
        j := j + 1
      if j < n && cs[j]! == '[' then
        j := j + 1
        let mut depth : Nat := 1
        let mut buf : Array Char := #[]
        while j < n && depth > 0 do
          let ch := cs[j]!
          if ch == '[' then depth := depth + 1
          else if ch == ']' then depth := depth - 1
          if depth > 0 then buf := buf.push ch
          j := j + 1
        blocks := blocks.push (String.ofList buf.toList)
        i := j
      else
        i := i + kw.size
    else
      i := i + 1
  return blocks

def resolveByUserName (env : Lean.Environment) (target : Lean.Name) :
    Except String (Lean.Name × Lean.ConstantInfo) :=
  match env.find? target with
  | some info => .ok (target, info)
  | none =>
    let hits := env.constants.fold (init := #[]) fun acc nm info =>
      if Lean.privateToUserName? nm == some target then acc.push (nm, info) else acc
    if hits.size == 1 then .ok hits[0]!
    else if hits.isEmpty then .error s!"missing declaration: {target}"
    else .error s!"ambiguous private declaration {target}: {hits.map (·.1)}"

end AuditHelpers

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut violations : Array String := #[]

  -- Tier 0: Statement.lean .olean isolation check (trustLevel := 0, loadExts := false)
  IO.println "=== Tier 0: FaultTolerantOversight.Statement .olean Isolation Check ==="
  let stmtMod : Name := `FaultTolerantOversight.Statement
  Lean.initSearchPath (← Lean.findSysroot)
  let stmtEnv ← Lean.importModules #[{ module := stmtMod }] {} (trustLevel := 0) (loadExts := false)
  let mut stmtDirectCount : Nat := 0
  let mut stmtTransCount : Nat := 0
  let mut stmtUserThmCount : Nat := 0
  let mut stmtIntThmCount : Nat := 0
  let mut stmtNonIntCount : Nat := 0
  let mut stmtTotalCount : Nat := 0
  match stmtEnv.getModuleIdx? stmtMod with
  | none => violations := violations.push s!"[Tier 0] module {stmtMod} missing after importModules"
  | some mIdx =>
    let modData := stmtEnv.header.moduleData[mIdx.toNat]!
    stmtDirectCount := modData.imports.size
    for imp in modData.imports do
      if !AuditHelpers.isAllowedStmtImport imp.module then
        violations := violations.push s!"[Tier 0] disallowed direct import in {stmtMod}: {imp.module}"
    for m in stmtEnv.header.moduleNames do
      if m != stmtMod then
        stmtTransCount := stmtTransCount + 1
        if AuditHelpers.isOwnPkgModule m then
          violations := violations.push s!"[Tier 0] transitive own-package import in {stmtMod}: {m}"
    let privStmtEnv := stmtEnv.setExporting false
    for cName in modData.constNames do
      let some cInfo := privStmtEnv.find? cName | continue
      stmtTotalCount := stmtTotalCount + 1
      let isAux := AuditHelpers.isCompilerAuxName cName
      if !isAux then stmtNonIntCount := stmtNonIntCount + 1
      match cInfo with
      | .thmInfo _ =>
        if isAux then stmtIntThmCount := stmtIntThmCount + 1
        else
          stmtUserThmCount := stmtUserThmCount + 1
          violations := violations.push s!"[Tier 0] non-internal theorem in {stmtMod}: {cName}"
      | .axiomInfo _ =>
        violations := violations.push s!"[Tier 0] custom axiom in {stmtMod}: {cName}"
      | _ => pure ()
    if stmtUserThmCount == 0 then
      IO.println s!"  [OK-T0] {stmtMod}: directImports={stmtDirectCount} (all Init/Std/Mathlib), transitiveOtherMods={stmtTransCount} (0 own-pkg), userThms=0, internalAuxThms={stmtIntThmCount}, nonIntDecls={stmtNonIntCount}, totalDecls={stmtTotalCount}"

  -- Tier 1a: Computable defs (standard 3 axioms, !isNoncomputable && !isUnsafe)
  let allowedStd : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let tier1aTargets : List Name := [
    `FaultTolerantOversight.xorSet,
    `FaultTolerantOversight.disagreeSet,
    `FaultTolerantOversight.hammingDist,
    `FaultTolerantOversight.sensitiveBlocks,
    `FaultTolerantOversight.minimalSensitiveBlocks,
    `FaultTolerantOversight.instancePromise,
    `FaultTolerantOversight.OracleArity,
    `FaultTolerantOversight.OracleTree.leaf,
    `FaultTolerantOversight.OracleTree.query,
    `FaultTolerantOversight.OracleTree.chance,
    `FaultTolerantOversight.OracleTree.queryDepth,
    `FaultTolerantOversight.OracleTree.distinctQueryBound,
    `FaultTolerantOversight.OracleTree.maxDistinctQueries,
    `FaultTolerantOversight.OracleTree.accProb,
    `FaultTolerantOversight.debateAccProb,
    `FaultTolerantOversight.powersetLe,
    `FaultTolerantOversight.liftedFBSLPObj,
    `FaultTolerantOversight.BitQueryTree.eval,
    `FaultTolerantOversight.BitQueryTree.oracleQueriesOn,
    `FaultTolerantOversight.pureMixedP1,
    `FaultTolerantOversight.pureMixedP0,
    `FaultTolerantOversight.vec3,
    `FaultTolerantOversight.histU1,
    `FaultTolerantOversight.histU0,
    `FaultTolerantOversight.ftdqcMajorityLoop,
    `FaultTolerantOversight.ftdqcVerifier,
    `FaultTolerantOversight.maj7Promise,
    `FaultTolerantOversight.graphC5,
    `FaultTolerantOversight.graphK12,
    `FaultTolerantOversight.graphK33,
    `FaultTolerantOversight.c5BlockFamily
  ]
  IO.println "=== Tier 1a: Computable Defs (standard 3 axioms, computable=true, unsafe=false) ==="
  for userNm in tier1aTargets do
    match AuditHelpers.resolveByUserName env userNm with
    | .error msg => violations := violations.push s!"[Tier 1a] {msg}"
    | .ok (declName, info) =>
      let isNoncomp := Lean.isNoncomputable env declName
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowedStd.contains ax
      if isNoncomp then violations := violations.push s!"[Tier 1a] {userNm} is noncomputable"
      if isUns then violations := violations.push s!"[Tier 1a] {userNm} is unsafe"
      if !disallowed.isEmpty then
        violations := violations.push s!"[Tier 1a] {userNm} disallowed axioms: {disallowed.toList}"
      if !isNoncomp && !isUns && disallowed.isEmpty then
        IO.println s!"  [OK-T1a] {userNm} : {axioms.toList} (computable=true, unsafe=false)"

  -- Tier 1b: Choice-free computable defs (strictly [propext, Quot.sound], zero Classical.choice)
  let allowedChoiceFree : List Name := [``propext, ``Quot.sound]
  let tier1bTargets : List Name := [
    `FaultTolerantOversight.runTranscriptAux,
    `FaultTolerantOversight.runTranscript,
    `FaultTolerantOversight.hubCNF,
    `FaultTolerantOversight.evalCircuitFuel,
    `FaultTolerantOversight.evalCircuitTrace,
    `FaultTolerantOversight.evalCircuit,
    `FaultTolerantOversight.BitQueryArity,
    `FaultTolerantOversight.BitQueryTree.leaf,
    `FaultTolerantOversight.BitQueryTree.readBit,
    `FaultTolerantOversight.BitQueryTree.queryOracle,
    `FaultTolerantOversight.BitQueryTree.transcriptQueries,
    `FaultTolerantOversight.BitQueryTree.oracleQueries,
    `FaultTolerantOversight.concat4Bits,
    `FaultTolerantOversight.pureP1Strat,
    `FaultTolerantOversight.pureP0Strat,
    `FaultTolerantOversight.hubRef,
    `FaultTolerantOversight.hubCoord,
    `FaultTolerantOversight.spokeL,
    `FaultTolerantOversight.spokeR,
    `FaultTolerantOversight.hubBlock,
    `FaultTolerantOversight.u1Count,
    `FaultTolerantOversight.bayesErrNat,
    `FaultTolerantOversight.decodeBits,
    `FaultTolerantOversight.readNatBits,
    `FaultTolerantOversight.encodeFTDQCResp1,
    `FaultTolerantOversight.encodeFTDQCResp0,
    `FaultTolerantOversight.ftdqcCheckGate,
    `FaultTolerantOversight.ordPair,
    `FaultTolerantOversight.maj7Circuit
  ]
  IO.println "=== Tier 1b: Choice-Free Computable Defs (strictly [propext, Quot.sound], zero choice) ==="
  for userNm in tier1bTargets do
    match AuditHelpers.resolveByUserName env userNm with
    | .error msg => violations := violations.push s!"[Tier 1b] {msg}"
    | .ok (declName, info) =>
      let isNoncomp := Lean.isNoncomputable env declName
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowedChoiceFree.contains ax
      if isNoncomp then violations := violations.push s!"[Tier 1b] {userNm} is noncomputable"
      if isUns then violations := violations.push s!"[Tier 1b] {userNm} is unsafe"
      if !disallowed.isEmpty then
        violations := violations.push s!"[Tier 1b] {userNm} axioms outside [propext, Quot.sound]: {disallowed.toList}"
      if !isNoncomp && !isUns && disallowed.isEmpty then
        IO.println s!"  [OK-T1b] {userNm} : {axioms.toList} (computable=true, unsafe=false)"

  -- Tier 2: Headline & principal theorems across all 10 proof modules
  let tier2Targets : List Name := [
    -- Master (7 headline spec theorems)
    `FaultTolerantOversight.foundationSpec,
    `FaultTolerantOversight.mainTheorem1Spec,
    `FaultTolerantOversight.mainTheorem2Spec,
    `FaultTolerantOversight.mainTheorem3Spec,
    `FaultTolerantOversight.mainTheorem4Spec,
    `FaultTolerantOversight.nonVacuitySpec,
    `FaultTolerantOversight.faultTolerantOversightMasterSpec,
    -- KyFanLP (11)
    `FaultTolerantOversight.kyFanNorm_le_variational,
    `FaultTolerantOversight.kyFanNorm_variational_attained,
    `FaultTolerantOversight.variational_le_trimSum,
    `FaultTolerantOversight.trimSum_variational_attained,
    `FaultTolerantOversight.compact_convex_finset_minimax,
    `FaultTolerantOversight.fbs_weak_duality,
    `FaultTolerantOversight.fbs_strong_duality,
    `FaultTolerantOversight.lifted_fbs_lp_equiv,
    `FaultTolerantOversight.fbs_k0_recovery,
    `FaultTolerantOversight.pvg_1query_le_fbs,
    `FaultTolerantOversight.main_thm_1b_pvg,
    -- MinimaxCore (7)
    `FaultTolerantOversight.debate_impossibility_le_2k,
    `FaultTolerantOversight.pvg_impossibility_le_2k,
    `FaultTolerantOversight.debate_1query_upper,
    `FaultTolerantOversight.debate_1query_lower,
    `FaultTolerantOversight.main_thm_1b_debate,
    `FaultTolerantOversight.pvg_uniform_floor,
    `FaultTolerantOversight.main_thm_1a_dichotomy,
    -- HubSeparation (8)
    `FaultTolerantOversight.hub_instancePromise_exactSep,
    `FaultTolerantOversight.hub_k0_pvg_gap_one,
    `FaultTolerantOversight.hub_uniform_fbsPrimalObj,
    `FaultTolerantOversight.hub_abstain_fbsPrimalObj,
    `FaultTolerantOversight.hub_k1_fbs_upper,
    `FaultTolerantOversight.hub_k1_naive_upper,
    `FaultTolerantOversight.hub_adaptive_pvg_lower_bound,
    `FaultTolerantOversight.main_thm_1c_hub,
    -- SycophancyPhase (10)
    `FaultTolerantOversight.eom_dominance_reductions,
    `FaultTolerantOversight.eom_sym_reduction,
    `FaultTolerantOversight.eom_sym_reduction_both,
    `FaultTolerantOversight.eom_region1_zero,
    `FaultTolerantOversight.eom_region2_braess,
    `FaultTolerantOversight.eom_region3_snapback,
    `FaultTolerantOversight.eom_q1_braess_floor_and_gammaW,
    `FaultTolerantOversight.eom_block_module_exact_saddle,
    `FaultTolerantOversight.eom_k1_exact_saddle,
    `FaultTolerantOversight.main_thm_2ab_sycophancy_phase,
    -- SycophancyK2 (5)
    `FaultTolerantOversight.eom_anti_bang_bang,
    `FaultTolerantOversight.k2_subregime_A,
    `FaultTolerantOversight.k2_subregime_B,
    `FaultTolerantOversight.k2_subregime_C,
    `FaultTolerantOversight.main_thm_2c_sycophancy_k2,
    -- CondorcetBreadth (10)
    `FaultTolerantOversight.allocation_zero_error_kyFan_and_breadth,
    `FaultTolerantOversight.errBreadth_parity_plateau,
    `FaultTolerantOversight.errBreadth_condorcet_step,
    `FaultTolerantOversight.binomial_unimodality_likelihood_ratio,
    `FaultTolerantOversight.debate_breadth_upper_distinct,
    `FaultTolerantOversight.debate_breadth_upper,
    `FaultTolerantOversight.debate_breadth_lower,
    `FaultTolerantOversight.strict_breadth_dominance_odd,
    `FaultTolerantOversight.parity_plateau_break,
    `FaultTolerantOversight.main_thm_3a,
    -- FTDQC (6)
    `FaultTolerantOversight.ftdqc_det_lower_bound,
    `FaultTolerantOversight.ftdqcCheckGate_eval,
    `FaultTolerantOversight.ftdqcMajorityLoop_complete,
    `FaultTolerantOversight.ftdqcMajorityLoop_sound,
    `FaultTolerantOversight.ftdqc_circuit_upper_bound,
    `FaultTolerantOversight.main_thm_3b,
    -- GraphComplexity (6)
    `FaultTolerantOversight.mem_sensitiveBlocks_graph2CNF_iff,
    `FaultTolerantOversight.pad_disjoint_edge_vc_iff,
    `FaultTolerantOversight.graph2CNF_k0_triviality,
    `FaultTolerantOversight.graph2CNF_complexity_jumps,
    `FaultTolerantOversight.bipartite_konig_eq,
    `FaultTolerantOversight.main_thm_4b,
    -- NonVacuity (8)
    `FaultTolerantOversight.nv1_hub_witnesses,
    `FaultTolerantOversight.nv2_k2_and_eom_witnesses,
    `FaultTolerantOversight.nv3_condorcet_and_maj7_witness,
    `FaultTolerantOversight.nv4_c5_witness,
    `FaultTolerantOversight.nv4_k12_witness,
    `FaultTolerantOversight.nv4_k33_witness,
    `FaultTolerantOversight.nv5_five_block_fbs,
    `FaultTolerantOversight.non_vacuity_all
  ]
  IO.println "=== Tier 2: Principal Theorems Across All 10 Proof Modules (standard 3 axioms, safe) ==="
  for userNm in tier2Targets do
    match AuditHelpers.resolveByUserName env userNm with
    | .error msg => violations := violations.push s!"[Tier 2] {msg}"
    | .ok (declName, info) =>
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowedStd.contains ax
      if isUns then violations := violations.push s!"[Tier 2] {userNm} is unsafe"
      if !disallowed.isEmpty then
        violations := violations.push s!"[Tier 2] {userNm} disallowed axioms: {disallowed.toList}"
      if !isUns && disallowed.isEmpty then
        IO.println s!"  [OK-T2] {userNm} : {axioms.toList}"

  -- Tier 3: Fail-closed compiler-override & unsafe source guard across all 12 exported .lean files
  IO.println "=== Tier 3: Exported .lean Compiler-Override & Unsafe Source Guard ==="
  let pkgDir : System.FilePath := "FaultTolerantOversight"
  let entries ← pkgDir.readDir
  let mut leanFiles : Array System.FilePath := #["FaultTolerantOversight.lean"]
  for entry in entries do
    if entry.fileName.endsWith ".lean" then
      leanFiles := leanFiles.push entry.path
  if leanFiles.size != 12 then
    violations := violations.push
      s!"[Tier 3] expected exactly 12 exported .lean files (11 modules + thin barrel), found {leanFiles.size}"
  let forbiddenIdents : List String := ["unsafe", "implemented_by", "csimp"]
  let forbiddenAttrTokens : List String := ["implemented_by", "extern", "csimp"]
  for fp in leanFiles do
    let vBefore := violations.size
    let raw ← IO.FS.readFile fp
    let stripped := AuditHelpers.stripLeanCommentsAndStrings raw
    let toks := AuditHelpers.extractIdentTokens stripped
    for bad in forbiddenIdents do
      if toks.contains bad then
        violations := violations.push s!"[Tier 3] {fp}: forbidden token `{bad}`"
    for blk in AuditHelpers.extractAttrBlocks stripped do
      let btoks := AuditHelpers.extractIdentTokens blk
      for bad in forbiddenAttrTokens do
        if btoks.contains bad then
          violations := violations.push s!"[Tier 3] {fp}: forbidden compiler attribute `[...{bad}...]`"
    if violations.size == vBefore then
      IO.println s!"  [OK-SRC] {fp} (0 unsafe / implemented_by / extern / csimp)"

  if !violations.isEmpty then
    throwError m!"FAIL-CLOSED AUDIT FAILED:\n{String.intercalate "\n" violations.toList}"
  IO.println s!"AXIOM_AUDIT_PASS: Tier 0 (Statement.olean isolated: {stmtDirectCount} Init/Std/Mathlib direct imports, 0 own-pkg transitive, 0 user thms, {stmtIntThmCount} compiler-aux thms, {stmtNonIntCount}/{stmtTotalCount} decls), Tier 1a ({tier1aTargets.length} computable defs, std axioms), Tier 1b ({tier1bTargets.length} choice-free computable defs, [propext, Quot.sound]), Tier 2 ({tier2Targets.length} principal theorems across 10 proof modules), Tier 3 ({leanFiles.size} exported .lean files clean)."
