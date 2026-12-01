module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.tables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.tables

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.contextTables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.contextTables

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.replay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.replay

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.event_measurable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.event_measurable

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.resolved_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.resolved_table

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.context_replay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.context_replay

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.context_event_measurable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.context_event_measurable

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.first_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.first_table

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.initialized

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.initialized_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.initialized_context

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.tables
    [``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.view,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.parameters,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.primitive,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.capacity,
     ``FormalProof4FHE.HasteBoots.GoldCommonSourceTable.rectangular]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.contextTables
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.tables,
     ``FormalProof4FHE.HasteBoots.JointHashCache.project,
     ``FormalProof4FHE.HasteBoots.GoldContextInput.bytes,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.parameters]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.replay
    [``FormalProof4FHE.HasteBoots.OracleProgram.prefix_replay]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.event_measurable
    [``FormalProof4FHE.HasteBoots.OracleProgramHistory.event_measurable,
     ``FormalProof4FHE.HasteBoots.OracleProgram.prefix_replay]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.resolved_table
    [``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.resolved,
     ``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.sourceKeys_eq_native,
     ``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.first_entries]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.first_table
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.resolved_table,
     ``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.direct_sourceKeys]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.context_replay
    [``FormalProof4FHE.HasteBoots.OracleProgram.prefix_replay]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.context_event_measurable
    [``FormalProof4FHE.HasteBoots.OracleProgramHistory.event_measurable,
     ``FormalProof4FHE.HasteBoots.OracleProgram.prefix_replay]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.initialized
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEqualityExposure.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualitySources.parent_sources,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualitySources.product_shape_fits,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.first_table,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.selected_log,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleSelectedTable.view_table]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.initialized_context
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEqualityExposure.initialized,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.initialized_context_log,
     ``FormalProof4FHE.HasteBoots.ContextAtResolvedRead.cached_or_bad,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.resolved_table,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.selected_log,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleSelectedTable.view_table]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.initialized,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.initialized_context] do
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
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.tables,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.contextTables,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.replay,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.event_measurable,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.resolved_table,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.first_table,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.context_replay,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.context_event_measurable,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.initialized,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.initialized_context] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound,
        `FormalProof4FHE.HasteBoots.PackedSumcheckProbability.all_agree_bound, `FormalProof4FHE.HasteBoots.GoldEqualityPointLaw.assemble] do
      unless counts.getD forbidden 0 = 0 do
        throwError "context association must not assume adaptive uniformity or extension-field sampling"
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.tables,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionReadSource.contextTables] do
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
    unless counts.getD `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.Proof.coefficients 0 = 0 do
      throwError "pre-read source factory reads future root slots"


namespace ConstructedGoldClassicalExtractionReadSourceCases
open FormalProof4FHE.HasteBoots
open ConstructedGoldClassicalExtractionReadSource
-- The fixed-packet factory reads no future extraction proof or root slot.
example {Memory A : Type} (dummy : NativeRootMessage.Digest) (ctx : ConstructedGoldClassicalKeySwitchEntry.Context Memory)
    (replacement : NativeGoldKeySwitchWire.Extraction) (radius : ℕ)
    (packet : (OracleProgram.Program A ⊕ A) × List NativeTranscript.Observation) :
    tables dummy {ctx with proof := {ctx.proof with extraction := replacement}} radius packet = tables dummy ctx radius packet := rfl
example {Memory A : Type} (dummy : NativeRootMessage.Digest) (ctx : ConstructedGoldClassicalKeySwitchEntry.Context Memory)
    (replacement : NativePrefixCodec.Vector NativeRootMessage.Digest) (radius : ℕ)
    (packet : (OracleProgram.Program A ⊕ A) × List NativeTranscript.Observation) :
    tables dummy {ctx with proof := {ctx.proof with coefficients := replacement}} radius packet = tables dummy ctx radius packet := rfl
example {Memory : Type} (dummy : NativeRootMessage.Digest) (ctx : ConstructedGoldClassicalKeySwitchEntry.Context Memory)
    (memory : Memory) (radius position : ℕ)
    (reference : List (NativeCanonicalLookupWire.Source × ConstructedGoldClassicalExtractionPrefixSource.Table ctx)) :
    MeasurableSet {world | tables dummy ctx radius
      (OracleProgram.runPrefix position (ConstructedGoldClassicalKeySwitchEntry.program ctx memory) world).run = reference} :=
  event_measurable dummy ctx memory radius position (fun tables => tables = reference)
end ConstructedGoldClassicalExtractionReadSourceCases

namespace ExtractionContextTablesCases
open FormalProof4FHE.HasteBoots
open ConstructedGoldClassicalExtractionReadSource
example {Memory A : Type} (dummy : NativeRootMessage.Digest) (ctx : ConstructedGoldClassicalKeySwitchEntry.Context Memory)
    (radius : ℕ) (state : OracleProgram.Program A ⊕ A) : contextTables dummy ctx radius (state,[]) = [] := rfl
example {Memory A : Type} (dummy : NativeRootMessage.Digest) (ctx : ConstructedGoldClassicalKeySwitchEntry.Context Memory)
    (replacement : NativeGoldKeySwitchWire.Extraction) (radius : ℕ)
    (packet : (OracleProgram.Program A ⊕ A) × List NativeTranscript.Observation) :
    contextTables dummy {ctx with proof := {ctx.proof with extraction := replacement}} radius packet = contextTables dummy ctx radius packet := by
  simp only [contextTables,ConstructedGoldClassicalExtractionPrefixSource.parameters,ConstructedGoldClassicalExtractionOrigin.entry,tables]
  split <;> rfl
example {Memory A : Type} (dummy : NativeRootMessage.Digest) (ctx : ConstructedGoldClassicalKeySwitchEntry.Context Memory)
    (replacement : NativePrefixCodec.Vector NativeRootMessage.Digest) (radius : ℕ)
    (packet : (OracleProgram.Program A ⊕ A) × List NativeTranscript.Observation) :
    contextTables dummy {ctx with proof := {ctx.proof with coefficients := replacement}} radius packet = contextTables dummy ctx radius packet := by
  simp only [contextTables,ConstructedGoldClassicalExtractionPrefixSource.parameters,ConstructedGoldClassicalExtractionOrigin.entry,tables]
  split <;> rfl
example {Memory : Type} (dummy : NativeRootMessage.Digest) (ctx : ConstructedGoldClassicalKeySwitchEntry.Context Memory)
    (memory : Memory) (radius position : ℕ)
    (reference : List (NativeCanonicalLookupWire.Source × ConstructedGoldClassicalExtractionPrefixSource.Table ctx)) :
    MeasurableSet {world | contextTables dummy ctx radius
      (OracleProgram.runPrefix position (ConstructedGoldClassicalKeySwitchEntry.program ctx memory) world).run = reference} :=
  context_event_measurable dummy ctx memory radius position (fun tables => tables = reference)
end ExtractionContextTablesCases
