module
import all FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.rewidth' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.rewidth

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.batchQuery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.batchQuery

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.batchQuery_eq_sourceQuery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.batchQuery_eq_sourceQuery

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.projected_truth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.projected_truth

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.Terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.Terminal

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.Terminal.pointValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.Terminal.pointValue

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.terminal_wrong_implies_publicWrong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.terminal_wrong_implies_publicWrong

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.terminal_truth_or_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.terminal_truth_or_covered

open Lean Elab Command Meta

private partial def constantCounts (expression : Expr) (counts : Std.HashMap Name Nat := {}) : Std.HashMap Name Nat :=
  match expression with
  | .const name _ => counts.insert name (counts.getD name 0 + 1)
  | .app fn arg => constantCounts arg (constantCounts fn counts)
  | .lam _ type body _ | .forallE _ type body _ => constantCounts body (constantCounts type counts)
  | .letE _ type value body _ => constantCounts body (constantCounts value (constantCounts type counts))
  | .mdata _ body | .proj _ _ body => constantCounts body counts
  | _ => counts

run_cmd do
  for theoremName in
      [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.batchQuery_eq_sourceQuery,
       ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.terminal_wrong_implies_publicWrong,
       ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.terminal_truth_or_covered] do
    let declaration ← getConstInfo theoremName
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        let mut names : List Name := []
        for argument in arguments do
          let localDeclaration ← argument.fvarId!.getDecl
          names := localDeclaration.userName :: names
          let counts := constantCounts localDeclaration.type
          for forbidden in [``prEvent, ``IsPrimitiveRoot, ``Code.minDist,
              ``FormalProof4FHE.HasteBoots.CacheBackedCodeOrigin.Origin,
              ``FormalProof4FHE.HasteBoots.GoldHistorySourceTable.Geometry,
              ``FormalProof4FHE.HasteBoots.NativeGoldBatchCalibration.Matches,
              ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.PublicWrong,
              ``FormalProof4FHE.HasteBoots.AcceptedBatchAdaptiveCoverage.Covered] do
            unless counts.getD forbidden 0 = 0 do
              throwError "native scalar terminal assumes a source, calibration or covered failure certificate"
        for forbidden in [`tables, `geometry, `capacity, `width, `shape, `small, `correct, `truthful, `safe] do
          if names.contains forbidden then
            throwError "native scalar terminal must derive {forbidden}"
        for required in [`bundle, `stage, `original, `runtime, `world, `work, `prepared] do
          unless names.contains required do
            throwError "native scalar terminal lost {required}"
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.Terminal.mk
  liftTermElabM do
    forallTelescope declaration.type fun arguments _ => do
      let mut names : List Name := []
      for argument in arguments do
        let localDeclaration ← argument.fvarId!.getDecl
        names := localDeclaration.userName :: names
        let counts := constantCounts localDeclaration.type
        for forbidden in [``FormalProof4FHE.HasteBoots.ExtensionQuery.evaluate,
            ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.scalar,
            ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.publicCube,
            ``FormalProof4FHE.HasteBoots.ScalarNativeSourceHealing.truth,
            ``FormalProof4FHE.HasteBoots.AcceptedBatchAdaptiveCoverage.Covered] do
          unless counts.getD forbidden 0 = 0 do
            throwError "native terminal receipts must not contain semantic correctness certificates"
      for required in [`index, `rawPoint, `rawQuery, `built, `wire, `converted, `queryAt,
          `inserted, `received, `valueAt, `matched, `output, `projected] do
        unless names.contains required do
          throwError "native terminal receipts must retain {required}"
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.terminal_truth_or_covered
  liftTermElabM do
    forallTelescope declaration.type fun arguments conclusion => do
      for required in [`program, `terminal, `accepted] do
        let mut found := false
        for argument in arguments do
          let localDeclaration ← argument.fvarId!.getDecl
          if localDeclaration.userName == required then found := true
        unless found do throwError "native scalar terminal coverage lost {required}"
      let counts := constantCounts conclusion
      for required in [``Or, ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.scalar,
          ``FormalProof4FHE.HasteBoots.AcceptedBatchAdaptiveCoverage.Covered,
          ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.Terminal.pointValue,
          ``FormalProof4FHE.HasteBoots.OracleProgram.run] do
        unless counts.getD required 0 = 1 do
          throwError "native scalar terminal must retain one exact public truth/causal failure disjunction"
  let .thmInfo theoremInfo := declaration | throwError "native scalar terminal coverage must be a theorem"
  let counts := constantCounts theoremInfo.value
  for required in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpeningCoverage.accepted_public_wrong_covered,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.terminal_wrong_implies_publicWrong] do
    unless counts.getD required 0 = 1 do
      throwError "native scalar terminal must use the actual native source-to-causal-opening bridge"
