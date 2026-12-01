module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEarlySource
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsSourceLogIdentitySmoke
import all FormalProof4FHETest.HasteBootsHistorySourceSmoke

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEarlySource.Frozen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEarlySource.Frozen

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEarlySource.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEarlySource.initialized

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEarlySource.initialized_output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEarlySource.initialized_output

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEarlySource.Frozen
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEarlyHistory.before,
     ``FormalProof4FHE.HasteBoots.SourceHistoryOwnerLog.selected,
     ``FormalProof4FHE.HasteBoots.GoldCommonSourceTable.rectangular,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionOrigin.origin]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEarlySource.initialized
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEarlyHistory.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldBatchPcsProgram.completed_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldBatchPreparedSnapshot.framed,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEarlyHistory.initialized_cut,
     ``FormalProof4FHE.HasteBoots.SourceHistoryOwnerLog.selected_append,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.selected_log,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleSelectedTable.view_table]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEarlySource.initialized_output
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEarlySource.initialized,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSourceOutput.initialized]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEarlySource.initialized,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEarlySource.initialized_output] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial, `IsPrimitiveRoot,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldPbsNttLoop.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldPbsNttLoop.Trace,
              `FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.Trace,
              `FormalProof4FHE.HasteBoots.NativeGoldBatchPcsProgram.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldBatchSourceRisk.Framed,
              `FormalProof4FHE.HasteBoots.NativeGoldBatchAnySourceRisk.Accepted,
              `FormalProof4FHE.HasteBoots.CacheBackedSingleOpening.Origin,
              `FormalProof4FHE.HasteBoots.SingleOpeningRectangularAcceptance.View,
              `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.View,
              `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Framed,
              `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Accepted,
              `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.HasSource,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "{name} assumes forbidden certificate {forbidden}"
          unless ← isProp (← argument.fvarId!.getDecl).type do
            for forbidden in [`FormalProof4FHE.HasteBoots.NativeTranscript.Observation, `FormalProof4FHE.HasteBoots.NativeRootFamilySourceSelection.Log, `MerkleTreeExtractor.QueryLog] do
              unless counts.getD forbidden 0 = 0 do
                throwError "initialized early source takes an independent history or source log"
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.native_soundness_bound,
        `FormalProof4FHE.HasteBoots.PackedSumcheckProbability.all_agree_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "early source ordering must not assume independent uniform adaptive transcript coins"
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEarlySource.initialized_output] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.NativeKeySwitch.product,
        `FormalProof4FHE.HasteBoots.NativeKeySwitch.Valid, `FormalProof4FHE.HasteBoots.NativePBS.evaluate] do
      unless counts.getD forbidden 0 = 0 do
        throwError "early source output must retain corrected canonical switching"

namespace ConstructedGoldClassicalExtractionEarlySourceCases
open FormalProof4FHE.HasteBoots
open HasteBootsBatchMeaningSmoke (root)
open SourceLogIdentitySmoke
open NativeTranscript (Observation)
-- A later single opening and extra hash work retain the earlier batch owner's log.
example (suffix : List Observation) :
    SourceHistoryOwnerLog.selected (history++suffix) batch.data.context batch.data.root = original := by
  rw [SourceHistoryOwnerLog.selected_append root history suffix batch.data.context batch.data.root 0 original
    (NativeGoldBatchFirstFieldSource.recover_snapshot root history batch batchParsed original firstRecovered 0)]
  exact HistorySourceSmoke.selected_original
-- The cumulative log and the early source log are different actual objects.
example : (NativeGoldBatchFamilyAvailability.reconstructed root history).hash.log.length = 3 ∧
    (SourceHistoryOwnerLog.selected history batch.data.context batch.data.root).length = 1 := by
  rw [NativeGoldBatchFamilyAvailability.reconstructed_hash,HistorySourceSmoke.selected_original]
  decide +kernel
-- Empty output does not freeze the source before the next hash operation.
example : (SourceHistoryOwnerLog.selected
    [.hash [10] (List.ofFn root),.output firstInput 0 [],.hash [11] (List.ofFn root)] batch.data.context batch.data.root).length = 2 := by decide +kernel
end ConstructedGoldClassicalExtractionEarlySourceCases
