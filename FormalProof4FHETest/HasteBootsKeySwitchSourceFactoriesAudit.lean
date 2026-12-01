module
import all FormalProof4FHE.HasteBoots.KeySwitchSourceFactories
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.known_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.known_geometry

/-- info: 'FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.known_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.known_parameters

/-- info: 'FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.ntt_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.ntt_parameters

/-- info: 'FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.reconstruction_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.reconstruction_parameters

/-- info: 'FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.product_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.product_parameters

/-- info: 'FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.setup_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.setup_parameters

/-- info: 'FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.extraction_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.extraction_parameters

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
  for (theoremName, reader, factory) in
      [(``FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.known_parameters,
        ``FormalProof4FHE.HasteBoots.DecodedKnownInput.parameters,
        ``FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.known),
       (``FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.ntt_parameters,
        ``FormalProof4FHE.HasteBoots.PaddedStageSourceInterpretation.nttParameters,
        ``FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.ntt),
       (``FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.reconstruction_parameters,
        ``FormalProof4FHE.HasteBoots.PaddedStageSourceInterpretation.linearParameters,
        ``FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.reconstruction),
       (``FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.product_parameters,
        ``FormalProof4FHE.HasteBoots.PaddedStageSourceInterpretation.zeroParameters,
        ``FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.product),
       (``FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.setup_parameters,
        ``FormalProof4FHE.HasteBoots.ExecutedHonestProductKey.parameters,
        ``FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.product),
       (``FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.extraction_parameters,
        ``FormalProof4FHE.HasteBoots.PaddedStageSourceInterpretation.publicZeroParameters,
        ``FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.extraction)] do
    let declaration ← getConstInfo theoremName
    liftTermElabM do
      forallTelescopeReducing declaration.type fun arguments conclusion => do
        let mut names : List Name := []
        for argument in arguments do
          let localDeclaration ← argument.fvarId!.getDecl
          names := localDeclaration.userName :: names
          let counts := constantCounts localDeclaration.type
          for forbidden in [reader, ``prEvent,
              `FormalProof4FHE.HasteBoots.PackedPBSJointSetupExtractionAssociation.SourceAssociation] do
            unless counts.getD forbidden 0 = 0 do
              throwError "tail factory must derive its source decoder in {localDeclaration.userName}"
        unless names.contains `source && names.contains `raw && names.contains `fits do
          throwError "tail factory lost the retained source, logical fit or actual raw callback"
        let counts := constantCounts conclusion
        unless counts.getD reader 0 > 0 && counts.getD factory 0 > 0 do
          throwError "tail factory conclusion lost its actual constructor or decoder reader"
