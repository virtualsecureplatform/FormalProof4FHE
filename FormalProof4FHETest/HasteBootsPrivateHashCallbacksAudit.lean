module
import all FormalProof4FHE.HasteBoots.PrivateHashCallbacks
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.PrivateHashCallbacks.batch_scoped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PrivateHashCallbacks.batch_scoped

/-- info: 'FormalProof4FHE.HasteBoots.PrivateHashCallbacks.single_scoped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PrivateHashCallbacks.single_scoped

/-- info: 'FormalProof4FHE.HasteBoots.PrivateHashCallbacks.matrix_scoped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PrivateHashCallbacks.matrix_scoped

/-- info: 'FormalProof4FHE.HasteBoots.PrivateHashCallbacks.ntt_scoped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PrivateHashCallbacks.ntt_scoped

/-- info: 'FormalProof4FHE.HasteBoots.PrivateHashCallbacks.linear_scoped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PrivateHashCallbacks.linear_scoped

/-- info: 'FormalProof4FHE.HasteBoots.PrivateHashCallbacks.zero_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PrivateHashCallbacks.zero_scoped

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
  for (theoremName, constructor, predicate) in
      [(``FormalProof4FHE.HasteBoots.PrivateHashCallbacks.batch_scoped,
        ``FormalProof4FHE.HasteBoots.PrivateHashCallbacks.batch,
        ``FormalProof4FHE.HasteBoots.MatrixOpeningRecordScope.BatchCallbacks),
       (``FormalProof4FHE.HasteBoots.PrivateHashCallbacks.single_scoped,
        ``FormalProof4FHE.HasteBoots.PrivateHashCallbacks.single,
        ``FormalProof4FHE.HasteBoots.MatrixOpeningRecordScope.BatchCallbacks),
       (``FormalProof4FHE.HasteBoots.PrivateHashCallbacks.matrix_scoped,
        ``FormalProof4FHE.HasteBoots.PrivateHashCallbacks.matrix,
        ``FormalProof4FHE.HasteBoots.MatrixOpeningRecordScope.MatrixCallbacks),
       (``FormalProof4FHE.HasteBoots.PrivateHashCallbacks.ntt_scoped,
        ``FormalProof4FHE.HasteBoots.PrivateHashCallbacks.ntt,
        ``FormalProof4FHE.HasteBoots.NTTRecordingScope.Callbacks),
       (``FormalProof4FHE.HasteBoots.PrivateHashCallbacks.linear_scoped,
        ``FormalProof4FHE.HasteBoots.PrivateHashCallbacks.linear,
        ``FormalProof4FHE.HasteBoots.LinearRecordingScope.Callbacks),
       (``FormalProof4FHE.HasteBoots.PrivateHashCallbacks.zero_scoped,
        ``FormalProof4FHE.HasteBoots.PrivateHashCallbacks.zero,
        ``FormalProof4FHE.HasteBoots.ZeroCheckRecordingScope.Callbacks)] do
    let declaration ← getConstInfo theoremName
    liftTermElabM do
      forallTelescopeReducing declaration.type fun arguments conclusion => do
        for argument in arguments do
          let localDeclaration ← argument.fvarId!.getDecl
          let counts := constantCounts localDeclaration.type
          for forbidden in [``FormalProof4FHE.HasteBoots.CheckpointRecordScope.Scoped,
              ``FormalProof4FHE.HasteBoots.MatrixOpeningRecordScope.BatchCallbacks,
              ``FormalProof4FHE.HasteBoots.MatrixOpeningRecordScope.MatrixCallbacks,
              ``FormalProof4FHE.HasteBoots.NTTRecordingScope.Callbacks,
              ``FormalProof4FHE.HasteBoots.ZeroCheckRecordingScope.Callbacks,
              ``FormalProof4FHE.HasteBoots.LinearRecordingScope.Callbacks] do
            unless counts.getD forbidden 0 = 0 do
              throwError "private/hash callback constructor assumes a recording certificate"
        let counts := constantCounts conclusion
        unless counts.getD constructor 0 = 1 && counts.getD predicate 0 = 1 do
          throwError "private/hash callback constructor lost its exact scope predicate"
