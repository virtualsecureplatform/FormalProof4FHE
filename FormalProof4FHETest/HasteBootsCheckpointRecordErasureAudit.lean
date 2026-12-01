module
import all FormalProof4FHE.HasteBoots.CheckpointRecordErasure
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.CheckpointRecordErasure.erase_pure' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CheckpointRecordErasure.erase_pure

/-- info: 'FormalProof4FHE.HasteBoots.CheckpointRecordErasure.erase_bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CheckpointRecordErasure.erase_bind

/-- info: 'FormalProof4FHE.HasteBoots.CheckpointRecordErasure.erase_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CheckpointRecordErasure.erase_map

/-- info: 'FormalProof4FHE.HasteBoots.CheckpointRecordErasure.erase_private' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CheckpointRecordErasure.erase_private

/-- info: 'FormalProof4FHE.HasteBoots.CheckpointRecordErasure.erase_hash' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CheckpointRecordErasure.erase_hash

/-- info: 'FormalProof4FHE.HasteBoots.CheckpointRecordErasure.erase_record' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CheckpointRecordErasure.erase_record

/-- info: 'FormalProof4FHE.HasteBoots.CheckpointRecordErasure.erase_scoped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CheckpointRecordErasure.erase_scoped

/-- info: 'FormalProof4FHE.HasteBoots.CheckpointRecordErasure.simulate_erase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CheckpointRecordErasure.simulate_erase

/-- info: 'FormalProof4FHE.HasteBoots.CheckpointRecordErasure.erase_idempotent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CheckpointRecordErasure.erase_idempotent

/-- info: 'FormalProof4FHE.HasteBoots.CheckpointRecordErasure.canonical_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CheckpointRecordErasure.canonical_erase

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
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.CheckpointRecordErasure.canonical_erase
  liftTermElabM do
    forallTelescopeReducing declaration.type fun arguments conclusion => do
      for argument in arguments do
        let localDeclaration ← argument.fvarId!.getDecl
        let counts := constantCounts localDeclaration.type
        unless counts.getD ``FormalProof4FHE.HasteBoots.CheckpointExecution.canonical 0 = 0 &&
            counts.getD ``FormalProof4FHE.HasteBoots.CheckpointRecordScope.Scoped 0 = 0 do
          throwError "canonical erasure must prove its operational equality without a scope certificate"
      let counts := constantCounts conclusion
      unless counts.getD ``FormalProof4FHE.HasteBoots.CheckpointExecution.canonical 0 = 2 &&
          counts.getD ``FormalProof4FHE.HasteBoots.CheckpointRecordErasure.erase 0 = 1 &&
          counts.getD ``simulateQ 0 = 2 do
        throwError "canonical erasure must preserve the full private/hash interpretation"
