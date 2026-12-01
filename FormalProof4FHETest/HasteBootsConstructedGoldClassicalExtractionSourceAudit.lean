module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.View' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.View

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.initialized_models' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.initialized_models

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.initialized_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.initialized_root

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.candidate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.candidate

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.candidate_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.candidate_unique

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.candidate_fold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.candidate_fold

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.wrong_value_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.wrong_value_iff

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.selected_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.selected_log

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.initialized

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.View
    [``FormalProof4FHE.HasteBoots.SingleOpeningRectangularAcceptance.View,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionOrigin.origin]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.initialized_models
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionObligations.initialized_native,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.prepare_spec]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.initialized_root
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.prepare_spec]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.candidate
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.View.cube,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.initialized_models]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.candidate_unique
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.View.cube_unique]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.candidate_fold
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.fold_models,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.View.fold_cube,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.initialized_models]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.wrong_value_iff
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.candidate_fold,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.claimed_words]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.selected_log
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.View.selected_log]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.initialized
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionOrigin.initialized,
     ``FormalProof4FHE.HasteBoots.SingleOpeningRectangularAcceptance.accepted_view_or_bad,
     ``FormalProof4FHE.HasteBoots.OracleProgram.run_replay]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.initialized_models,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.initialized_root,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource.initialized] do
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
