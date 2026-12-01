module
import all FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpeningCoverage
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpeningCoverage.accepted_public_wrong_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpeningCoverage.accepted_public_wrong_covered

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
  let declaration ← getConstInfo
    ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpeningCoverage.accepted_public_wrong_covered
  liftTermElabM do
    forallTelescope declaration.type fun arguments conclusion => do
      let mut names : List Name := []
      for argument in arguments do
        let localDeclaration ← argument.fvarId!.getDecl
        names := localDeclaration.userName :: names
        let counts := constantCounts localDeclaration.type
        for forbidden in [``prEvent, ``IsPrimitiveRoot, ``Code.minDist,
            ``FormalProof4FHE.HasteBoots.CacheBackedCodeOrigin.Origin,
            ``FormalProof4FHE.HasteBoots.NativeGoldBatchCalibration.Matches,
            ``FormalProof4FHE.HasteBoots.NativeGoldBatchCausalCoverage.FalseClaim,
            ``FormalProof4FHE.HasteBoots.AcceptedBatchAdaptiveCoverage.Covered,
            ``FormalProof4FHE.HasteBoots.ObservationReplay.Agrees,
            ``FormalProof4FHE.HasteBoots.ObservationReplay.Replayable,
            ``FormalProof4FHE.HasteBoots.GoldCommonSourceTable.cube] do
          unless counts.getD forbidden 0 = 0 do
            throwError "allocated causal coverage assumes a native source, replay or security certificate"
      for required in [`bundle, `stage, `runtime, `program, `accepted, `wrong] do
        unless names.contains required do
          throwError "allocated causal coverage must retain {required}"
      let counts := constantCounts conclusion
      for required in [``FormalProof4FHE.HasteBoots.AcceptedBatchAdaptiveCoverage.Covered,
          ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.context,
          ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.origin] do
        unless counts.getD required 0 = 1 do
          throwError "causal coverage must cover the same actual program and native allocated context"
  let .thmInfo theoremInfo := declaration | throwError "allocated causal coverage must be a theorem"
  let counts := constantCounts theoremInfo.value
  for required in [``FormalProof4FHE.HasteBoots.AcceptedBatchAdaptiveCoverage.accepted_coverage,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.public_wrong_implies_falseClaim] do
    unless counts.getD required 0 = 1 do
      throwError "causal coverage must derive falsity from public extraction and apply actual first-read coverage"
