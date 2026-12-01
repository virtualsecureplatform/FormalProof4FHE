module
import all FormalProof4FHE.HasteBoots.KeySwitchExtractionSourceAssociation
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.KeySwitchExtractionSourceAssociation.associated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.KeySwitchExtractionSourceAssociation.associated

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
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.KeySwitchExtractionSourceAssociation.associated
  liftTermElabM do
    forallTelescopeReducing declaration.type fun arguments conclusion => do
      let mut names : List Name := []
      for argument in arguments do
        let localDeclaration ← argument.fvarId!.getDecl
        names := localDeclaration.userName :: names
        let counts := constantCounts localDeclaration.type
        for forbidden in [``prEvent,
            `FormalProof4FHE.HasteBoots.PackedPBSJointSetupExtractionAssociation.SourceAssociation,
            ``FormalProof4FHE.HasteBoots.PaddedStageSourceInterpretation.nttParameters,
            ``FormalProof4FHE.HasteBoots.PaddedStageSourceInterpretation.publicZeroParameters] do
          unless counts.getD forbidden 0 = 0 do
            throwError "extraction association must be constructed in {localDeclaration.userName}"
        for forbidden in [``FormalProof4FHE.HasteBoots.HonestControlKeySetup.Receipt,
            ``FormalProof4FHE.HasteBoots.HonestSetupContinuation.Ready,
            ``FormalProof4FHE.HasteBoots.CheckpointExecution.Audited] do
          if localDeclaration.type.getAppFn.isConstOf forbidden then
            throwError "extraction association must use the actual supported verifier execution"
      for required in [`source, `fits, `rawFinalBase, `finalBuild, `rawExtractionBase,
          `extractionBuild, `original, `controlParameters, `controls] do
        unless names.contains required do
          throwError "extraction association lost actual model argument {required}"
      let counts := constantCounts conclusion
      unless counts.getD `FormalProof4FHE.HasteBoots.PackedPBSJointSetupExtractionAssociation.SourceAssociation 0 = 1 do
        throwError "extraction association must cover the full setup/extraction experiment"
      for required in [``FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.ntt,
          ``FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.extraction] do
        unless counts.getD required 0 > 0 do
          throwError "extraction association lost its actual source constructor"
