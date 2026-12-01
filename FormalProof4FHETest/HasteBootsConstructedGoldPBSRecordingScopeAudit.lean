module
import all FormalProof4FHE.HasteBoots.ConstructedGoldPBSRecordingScope
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPBSRecordingScope.prefix_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPBSRecordingScope.prefix_scoped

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
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldPBSRecordingScope.prefix_scoped
  liftTermElabM do
    forallTelescope declaration.type fun arguments conclusion => do
      let mut names : List Name := []
      for argument in arguments do
        let localDeclaration ← argument.fvarId!.getDecl
        names := localDeclaration.userName :: names
        let counts := constantCounts localDeclaration.type
        for forbidden in [``prEvent,
            ``FormalProof4FHE.HasteBoots.CheckpointRecordScope.Scoped,
            ``FormalProof4FHE.HasteBoots.NTTRecordingScope.Callbacks,
            ``FormalProof4FHE.HasteBoots.ZeroCheckRecordingScope.Callbacks,
            ``FormalProof4FHE.HasteBoots.LinearRecordingScope.Callbacks] do
          unless counts.getD forbidden 0 = 0 do
            throwError "allocated Gold prefix must construct its callback recording scope"
      for required in [`bundle, `enc, `psi, `primitive, `family, `inputs, `rawNTT, `rawHadamard, `rawFirst] do
        unless names.contains required do
          throwError "allocated Gold prefix lost its actual construction input {required}"
      let counts := constantCounts conclusion
      for required in [``FormalProof4FHE.HasteBoots.CheckpointRecordScope.Scoped,
          ``FormalProof4FHE.HasteBoots.PackedPBSFirstReconstruction.program,
          ``FormalProof4FHE.HasteBoots.PrivateHashCallbacks.ntt,
          ``FormalProof4FHE.HasteBoots.PrivateHashCallbacks.zero,
          ``FormalProof4FHE.HasteBoots.PrivateHashCallbacks.linear,
          ``FormalProof4FHE.HasteBoots.ConstructedGoldPBSRates.source] do
        unless counts.getD required 0 > 0 do
          throwError "allocated Gold prefix lost {required}"
