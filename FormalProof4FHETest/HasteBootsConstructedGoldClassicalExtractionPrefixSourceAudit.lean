module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.parameters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.parameters

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.primitive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.primitive

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.capacity

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.Table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.Table

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.key

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.table

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.initialized_context_prefix_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.initialized_context_prefix_log

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.initialized_context_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.initialized_context_log

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.initialized_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.initialized_key

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.initialized

open Lean Elab Command Meta

private partial def constants (expression : Expr) (counts : Std.HashMap Name Nat := {}) : Std.HashMap Name Nat :=
  match expression with
  | .const name _ => counts.insert name (counts.getD name 0 + 1)
  | .app fn arg => constants arg (constants fn counts)
  | .lam _ type body _ | .forallE _ type body _ => constants body (constants type counts)
  | .letE _ type value body _ => constants body (constants value (constants type counts))
  | .mdata _ body | .proj _ _ body => constants body counts
  | _ => counts

private def body (name : Name) : CommandElabM Expr := do
  match ← getConstInfo name with
  | .defnInfo info => pure info.value
  | .thmInfo info => pure info.value
  | _ => throwError "native packed declaration has no inspectable body"

private def requires (name : Name) (dependencies : List Name) : CommandElabM Unit := do
  let scope := name.getPrefix
  let mut counts := constants (← body name)
  let mut pending := counts.toList.map Prod.fst
  let mut visited : List Name := [name]
  while !pending.isEmpty do
    let some helper := pending.head? | break
    pending := pending.tail!
    if (scope.isPrefixOf helper || helper.toString.contains (scope.toString ++ ".")) && !visited.contains helper then
      visited := helper :: visited
      let declaration ← getConstInfo helper
      let value := match declaration with
        | .defnInfo info => some info.value
        | .thmInfo info => some info.value
        | _ => none
      if let some expression := value then
        let added := constants expression
        for (dependency, count) in added.toList do
          counts := counts.insert dependency (counts.getD dependency 0 + count)
          pending := dependency :: pending
  for dependency in dependencies do
    unless counts.getD dependency 0 > 0 do
      throwError "{name} must derive its result through {dependency}"


run_cmd do
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.parameters
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionOrigin.entry]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.primitive
    [``FormalProof4FHE.HasteBoots.NativeGoldParameterInitialization.code_primitive,
     ``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.entry_good]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.capacity
    [``FormalProof4FHE.HasteBoots.ConstructedGoldSourceDescriptor.symbol_capacity,
     ``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.entry_good]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.key
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.Proof.coefficients,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding.Bound.digits,
     ``FormalProof4FHE.HasteBoots.JointHashCache.project,
     ``FormalProof4FHE.HasteBoots.GoldContextInput.bytes]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.table
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.key,
     ``FormalProof4FHE.HasteBoots.GoldCommonSourceTable.rectangular,
     ``FormalProof4FHE.HasteBoots.SourceHistoryOwnerLog.selected,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.primitive,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.capacity]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.initialized_context_prefix_log
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEarlyHistory.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldBatchContextHistory.completed_context_log,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionCut.initialized]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.initialized_context_log
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.initialized_context_prefix_log,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionCut.resume_program]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.initialized_key
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.initialized_context_prefix_log,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionCut.initialized,
     ``FormalProof4FHE.HasteBoots.JointHashCache.project_valid,
     ``FormalProof4FHE.HasteBoots.GoldContextInput.input_eq,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.initialized_root]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.initialized
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.initialized_key,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEarlySource.initialized,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionCut.initialized]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.initialized_context_prefix_log,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.initialized_context_log,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.initialized_key,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.initialized] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial, `IsPrimitiveRoot,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.Header,
              `FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.Source,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.Traced,
              `FormalProof4FHE.HasteBoots.NativeTranscriptFraming.Framed,
              `FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends,
              `FormalProof4FHE.HasteBoots.ProgramFirstStreamRead.First,
              `FormalProof4FHE.HasteBoots.NativeGoldBatchSourceRisk.Framed,
              `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.View,
              `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Framed,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target,
              `FormalProof4FHE.HasteBoots.ResolvedContextTargets.Named,
              `FormalProof4FHE.HasteBoots.ProgramContextTarget.Bad,
              `FormalProof4FHE.HasteBoots.CacheBackedSingleOpening.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.Origin] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized endpoint assumes independent source, geometry, framing, read, context or security certificates"
          unless ← isProp (← argument.fvarId!.getDecl).type do
            for forbidden in [`FormalProof4FHE.HasteBoots.NativeTranscript.Observation, `FormalProof4FHE.HasteBoots.NativeRootFamilySourceSelection.Log, `MerkleTreeExtractor.QueryLog] do
              unless counts.getD forbidden 0 = 0 do
                throwError "initialized endpoint takes an independent history or source log"
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.parameters,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.primitive,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.capacity,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.key,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.table,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.initialized_context_prefix_log,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.initialized_context_log,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.initialized_key,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.initialized] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound,
        `FormalProof4FHE.HasteBoots.PackedSumcheckProbability.all_agree_bound, `FormalProof4FHE.HasteBoots.GoldEqualityPointLaw.assemble] do
      unless counts.getD forbidden 0 = 0 do
        throwError "context association must not assume adaptive uniformity or extension-field sampling"
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.key,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.table] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.InputIndexedOracle.World, `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.Work,
              `FormalProof4FHE.HasteBoots.NativeGoldPcsWorkers.Prepared, `FormalProof4FHE.HasteBoots.NativeGoldPcsWire.Query, `FormalProof4FHE.HasteBoots.NativeGoldPcsOpening.Opening] do
            unless counts.getD forbidden 0 = 0 do
              throwError "source factory takes an oracle world or future extraction data"
    let counts := constants (← body name)
    unless counts.getD `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.Proof.extraction 0 = 0 do
      throwError "source factory reads the future extraction certificate"


namespace ConstructedGoldClassicalExtractionPrefixSourceCases
open FormalProof4FHE.HasteBoots
open ConstructedGoldClassicalExtractionPrefixSource
-- Neither the source key nor the decoded table consumes the future extraction certificate.
example {Memory : Type} (ctx : ConstructedGoldClassicalKeySwitchEntry.Context Memory)
    (replacement : NativeGoldKeySwitchWire.Extraction)
    (packet : ConstructedGoldClassicalExtractionCut.Packet Memory × List NativeTranscript.Observation) :
    key {ctx with proof := {ctx.proof with extraction := replacement}} packet = key ctx packet := rfl
example {Memory : Type} (dummy : NativeRootMessage.Digest) (ctx : ConstructedGoldClassicalKeySwitchEntry.Context Memory)
    (replacement : NativeGoldKeySwitchWire.Extraction)
    (packet : ConstructedGoldClassicalExtractionCut.Packet Memory × List NativeTranscript.Observation) (radius : ℕ) :
    table dummy {ctx with proof := {ctx.proof with extraction := replacement}} packet radius = table dummy ctx packet radius := rfl
end ConstructedGoldClassicalExtractionPrefixSourceCases
