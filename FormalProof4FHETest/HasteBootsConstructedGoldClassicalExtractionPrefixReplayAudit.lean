module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixReplay
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixReplay.key_replay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixReplay.key_replay

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixReplay.table_replay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixReplay.table_replay

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixReplay.table_update_unobserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixReplay.table_update_unobserved

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixReplay.table_event_measurable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixReplay.table_event_measurable

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixReplay.initialized_output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixReplay.initialized_output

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixReplay.key_replay
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionCut.replay_worlds]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixReplay.table_replay
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionCut.replay_worlds]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixReplay.table_update_unobserved
    [``FormalProof4FHE.HasteBoots.ObservationReplay.update_unobserved,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionCut.replay]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixReplay.table_event_measurable
    [``FormalProof4FHE.HasteBoots.OracleProgramHistory.event_measurable,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionCut.replay]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixReplay.initialized_output
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.initialized,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource.initialized_key,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSourceOutput.initialized]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixReplay.initialized_output] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial, `IsPrimitiveRoot,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldBatchSourceRisk.Framed,
              `FormalProof4FHE.HasteBoots.CacheBackedSingleOpening.Origin,
              `FormalProof4FHE.HasteBoots.SingleOpeningRectangularAcceptance.View,
              `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.View,
              `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Framed,
              `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Accepted,
              `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.HasSource,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEarlySource.Frozen,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "{name} assumes forbidden certificate {forbidden}"
          unless ← isProp (← argument.fvarId!.getDecl).type do
            for forbidden in [`FormalProof4FHE.HasteBoots.NativeTranscript.Observation, `FormalProof4FHE.HasteBoots.NativeRootFamilySourceSelection.Log, `MerkleTreeExtractor.QueryLog] do
              unless counts.getD forbidden 0 = 0 do
                throwError "initialized prefix source takes an independent history or source log"
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixReplay.key_replay,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixReplay.table_replay,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixReplay.table_update_unobserved,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixReplay.table_event_measurable,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixReplay.initialized_output] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.native_soundness_bound,
        `FormalProof4FHE.HasteBoots.PackedSumcheckProbability.all_agree_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "prefix replay and measurability must not assume independent uniform adaptive transcript coins"
  let counts := constants (← body ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixReplay.initialized_output)
  for forbidden in [`FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.NativeKeySwitch.product,
      `FormalProof4FHE.HasteBoots.NativeKeySwitch.Valid, `FormalProof4FHE.HasteBoots.NativePBS.evaluate] do
    unless counts.getD forbidden 0 = 0 do
      throwError "prefix source output must retain corrected canonical switching"

namespace ConstructedGoldClassicalExtractionPrefixReplayCases
open FormalProof4FHE.HasteBoots
-- Equality with an entire arbitrary reference table is measurable without
-- imposing a measurable-space instance on the table or private memory type.
example {Memory : Type} (dummy : NativeRootMessage.Digest) (ctx : ConstructedGoldClassicalKeySwitchEntry.Context Memory)
    (memory : Memory) (radius : ℕ) (reference : ConstructedGoldClassicalExtractionPrefixSource.Table ctx) :
    MeasurableSet {world | ConstructedGoldClassicalExtractionPrefixSource.table dummy ctx
      (OracleProgram.run (ConstructedGoldClassicalExtractionCut.program ctx memory) world).run radius = some reference} :=
  ConstructedGoldClassicalExtractionPrefixReplay.table_event_measurable dummy ctx memory radius (fun result => result = some reference)
end ConstructedGoldClassicalExtractionPrefixReplayCases
