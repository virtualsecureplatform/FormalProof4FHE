module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSourceOutput
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSourceOutput.radius' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSourceOutput.radius

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSourceOutput.OpeningError' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSourceOutput.OpeningError

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSourceOutput.Coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSourceOutput.Coverage

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSourceOutput.view_output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSourceOutput.view_output

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSourceOutput.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSourceOutput.initialized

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSourceOutput.radius
    [``FormalProof4FHE.HasteBoots.ConstructedGoldArithmeticCalibration.radius]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSourceOutput.OpeningError
    [``FormalProof4FHE.HasteBoots.SingleOpeningRectangularData.claimed,
     ``FormalProof4FHE.HasteBoots.SingleOpeningRectangularAcceptance.View.table]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSourceOutput.Coverage
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.candidate,
     ``FormalProof4FHE.HasteBoots.NativeGoldExtractionCandidateCipher.increment,
     ``FormalProof4FHE.HasteBoots.CanonicalKeySwitch.switch,
     ``FormalProof4FHE.HasteBoots.CanonicalKeySwitch.increment,
     ``FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery.Algebraic,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSourceOutput.OpeningError]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSourceOutput.view_output
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionRecovery.initialized_output,
     ``FormalProof4FHE.HasteBoots.NativeGoldExtractionCandidateCipher.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldExtractionCandidateCipher.candidate_increment,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.wrong_value_iff]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSourceOutput.initialized
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.initialized,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.selected_log,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSourceOutput.view_output]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSourceOutput.initialized] do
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
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.TerminalEquation,
              `FormalProof4FHE.HasteBoots.CacheBackedSingleOpening.Origin,
              `FormalProof4FHE.HasteBoots.SingleOpeningRectangularAcceptance.View,
              `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.View,
              `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Framed,
              `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Accepted,
              `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.HasSource,
              `FormalProof4FHE.HasteBoots.SharedOpeningAvailability.SingleView,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized extraction source assumes an independent source, framing, code, geometry, draw, authentication or security certificate"
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.native_soundness_bound,
        `FormalProof4FHE.HasteBoots.PackedSumcheckProbability.all_agree_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "deterministic source recovery must not assume independent uniform adaptive transcript coins"
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSourceOutput.Coverage, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSourceOutput.view_output, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSourceOutput.initialized] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.NativeKeySwitch.product,
        `FormalProof4FHE.HasteBoots.NativeKeySwitch.Valid, `FormalProof4FHE.HasteBoots.NativePBS.evaluate] do
      unless counts.getD forbidden 0 = 0 do
        throwError "source recovery must target corrected canonical negative-mask switching"

namespace ConstructedGoldClassicalExtractionSourceOutputCases
open FormalProof4FHE.HasteBoots
-- Final extraction uses the final-coefficient allocation and decoder radius.
example : ClassicalGoldRoleBundle.roleIndex .finalCoefficients = 2 ∧
    NativeBrakedownCalibration.roleVariables .goldilocks
      (ConstructedGoldArithmeticCalibration.role .finalCoefficients) = 9 := by decide +kernel
example : 3*ConstructedGoldClassicalExtractionSourceOutput.radius <
    PCSParameters.distance
      (NativeBrakedownCalibration.height .goldilocks (ConstructedGoldArithmeticCalibration.role .finalCoefficients))
      (NativeBrakedownCalibration.message .goldilocks (ConstructedGoldArithmeticCalibration.role .finalCoefficients)) := by decide +kernel
end ConstructedGoldClassicalExtractionSourceOutputCases
