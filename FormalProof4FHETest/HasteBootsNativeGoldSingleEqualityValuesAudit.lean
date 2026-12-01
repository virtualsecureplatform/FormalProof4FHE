module
import all FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityValues
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldSingleEqualityHistoryAudit
import all FormalProof4FHETest.HasteBootsNativeGoldSingleFirstDataAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityValues.stored_points' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityValues.stored_points

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityValues.slices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityValues.slices

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityValues.miss_event' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityValues.miss_event

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityValues.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityValues.initialized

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityValues.stored_points
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.original_coordinate,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.address_eq,
     ``FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.points_apply]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityValues.slices
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityDetection.slice,
     ``FormalProof4FHE.HasteBoots.NativeGoldTailSource.roundTables]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityValues.miss_event
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroRecovery.EqualityMiss,
     ``FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.Miss]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityValues.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.draw,
     ``FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.values,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityValues.stored_points]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityValues.initialized] do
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
              `FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.Source,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.All,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs.Traced,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleZeroRecovery.EqualityMiss,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldBatchSourceRisk.Framed,
              `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Framed,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target,
              `FormalProof4FHE.HasteBoots.PrivateHashExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "{name} assumes independent source, draw, geometry, authentication or security certificates"
          unless ← isProp (← argument.fvarId!.getDecl).type do
            for forbidden in [`FormalProof4FHE.HasteBoots.NativeTranscript.Observation, `FormalProof4FHE.HasteBoots.NativeRootFamilySourceSelection.Log, `MerkleTreeExtractor.QueryLog] do
              unless counts.getD forbidden 0 = 0 do
                throwError "initialized endpoint takes an independent history or source log"
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityValues.stored_points,``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityValues.slices,``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityValues.miss_event,``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityValues.initialized] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.native_soundness_bound,
        `FormalProof4FHE.HasteBoots.PackedSumcheckProbability.all_agree_bound, `FormalProof4FHE.HasteBoots.GoldEqualityPointLaw.assemble] do
      unless counts.getD forbidden 0 = 0 do
        throwError "native base-field endpoint uses unrelated uniform-coin soundness or extension-field assembly"

namespace NativeGoldSingleEqualityValuesCases
open FormalProof4FHE.HasteBoots
open NativeGoldEqualityCases
private def rows (budget : ℕ) (request : NativeGoldPackedZeroVerifier.Request) (world : InputIndexedOracle.World) :=
  match NativeGoldEqualityVectorLaw.values 2 2 budget (NativeGoldPackedZeroFieldInvariant.fieldPhase request) world with
  | none => []
  | some matrix => List.ofFn (fun row => List.ofFn (matrix row))
example : rows 4 draw.request world = [[1,2],[3,4]] := by decide +kernel
example : rows 4 rejectedDraw.request rejected = [] := by decide +kernel
example : rows 5 rejectedDraw.request rejected = [[1,2],[3,4]] := by decide +kernel
-- A zero-coordinate equality draw completes without a positive stream read.
private def emptyDraw := zeroMachine.inner.draws[0]'(by decide +kernel)
example : emptyDraw.request.count.val = 0 := by decide +kernel
example : (NativeGoldEqualityVectorLaw.values 2 0 0 (NativeGoldPackedZeroFieldInvariant.fieldPhase emptyDraw.request) world).isSome = true := rfl
end NativeGoldSingleEqualityValuesCases
