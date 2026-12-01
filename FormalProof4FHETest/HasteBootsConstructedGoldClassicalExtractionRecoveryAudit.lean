module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionRecovery
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldExtractionObligationsAudit
import all FormalProof4FHETest.HasteBootsNativeGoldKeySwitchExtractionAudit

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionRecovery.degrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionRecovery.degrees

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionRecovery.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionRecovery.initialized

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionRecovery.initialized_output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionRecovery.initialized_output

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionRecovery.degrees
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.metadata_schema,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.metadata_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.reduced_spec]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionRecovery.initialized
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionObligations.initialized_native,
     ``FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery.initialized,
     ``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.stage_geometry,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionRecovery.degrees,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleFirstTailSource.round_count]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionRecovery.initialized_output
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionRecovery.initialized,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionMeaning.initialized_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldExtractionCells.coverage]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionRecovery.initialized,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionRecovery.initialized_output] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial, `IsPrimitiveRoot,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchLayout.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Trace,
              `FormalProof4FHE.HasteBoots.NativeGoldMatrixWeights.QueryValid,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFirstData.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleRoundData.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFirstHealing.SourceIdentity,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFirstHealing.Recovery,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFirstTailSource.Terminal,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleTailCrossing.Crossing,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleTailRecovery.RootEvent,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleRoundMeaning.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.TerminalEquation,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized algebraic recovery assumes an independent source, polynomial, geometry, draw, chain, terminal, authentication or security certificate"
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.native_soundness_bound,
        `FormalProof4FHE.HasteBoots.PackedSumcheckProbability.all_agree_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "deterministic recovery must not assume independent uniform adaptive transcript coins"
  let counts := constants (← body ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionRecovery.initialized_output)
  for forbidden in [`FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.NativeKeySwitch.product,
      `FormalProof4FHE.HasteBoots.NativeKeySwitch.Valid, `FormalProof4FHE.HasteBoots.NativePBS.evaluate] do
    unless counts.getD forbidden 0 = 0 do
      throwError "recovery must target corrected canonical negative-mask switching"

namespace ConstructedGoldClassicalExtractionRecoveryCases
open FormalProof4FHE.HasteBoots
open NativeGoldExtractionEventCases
example : (NativeGoldPackedZeroPreflight.metadata (NativeGoldKeySwitchExtraction.shape (context 0))).map
    (fun info => (info.degree,info.tailDegree)) = some (14,21) := by decide +kernel
example : (NativeGoldPackedZeroPreflight.metadata (NativeGoldKeySwitchExtraction.shape
    ⟨NativeGoldKeySwitchCases.input,NativeGoldKeySwitchCases.tables,NativeGoldPbsEntryCases.parent,13,0,0,0⟩)).map
    (fun info => (info.degree,info.tailDegree,info.reduced.numVariables.val)) = some (14,21,8) := by decide +kernel
example (info : NativeGoldPackedZeroPreflight.Info)
    (computed : NativeGoldPackedZeroPreflight.metadata (NativeGoldKeySwitchExtraction.shape (context 0)) = some info) :
    info.degree = 14 ∧ info.tailDegree = 21 := ConstructedGoldClassicalExtractionRecovery.degrees (context 0) rfl info computed
end ConstructedGoldClassicalExtractionRecoveryCases
