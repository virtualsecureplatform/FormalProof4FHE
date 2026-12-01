module
import all FormalProof4FHE.HasteBoots.NativeTerminalProjectionReceipts
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeTerminalProjectionReceipts.compressFrom_receipts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeTerminalProjectionReceipts.compressFrom_receipts

/-- info: 'FormalProof4FHE.HasteBoots.NativeTerminalProjectionReceipts.check_receipts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeTerminalProjectionReceipts.check_receipts

/-- info: 'FormalProof4FHE.HasteBoots.NativeTerminalProjectionReceipts.check_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeTerminalProjectionReceipts.check_projection

/-- info: 'FormalProof4FHE.HasteBoots.NativeTerminalProjectionReceipts.produced_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeTerminalProjectionReceipts.produced_projection

/-- info: 'FormalProof4FHE.HasteBoots.NativeTerminalProjectionReceipts.job_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeTerminalProjectionReceipts.job_projection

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
  for theoremName in [``FormalProof4FHE.HasteBoots.NativeTerminalProjectionReceipts.produced_projection,
      ``FormalProof4FHE.HasteBoots.NativeTerminalProjectionReceipts.job_projection] do
    let declaration ← getConstInfo theoremName
    liftTermElabM do
      forallTelescope declaration.type fun arguments conclusion => do
        for argument in arguments do
          let localDeclaration ← argument.fvarId!.getDecl
          let counts := constantCounts localDeclaration.type
          for forbidden in [``prEvent,
              ``FormalProof4FHE.HasteBoots.NativeGoldPostMap.project,
              ``FormalProof4FHE.HasteBoots.NativeGoldTerminalQueryMeaning.source,
              ``FormalProof4FHE.HasteBoots.ExtensionQuery.evaluate] do
            unless counts.getD forbidden 0 = 0 do
              throwError "raw projection receipt assumes a successful decoder or source truth"
        let counts := constantCounts conclusion
        unless counts.getD ``FormalProof4FHE.HasteBoots.NativeGoldPostMap.project 0 = 1 &&
            counts.getD ``Exists 0 = 1 do
          throwError "projection receipt must expose the actual raw native post-map return"
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.NativeTerminalProjectionReceipts.job_projection
  let .thmInfo theoremInfo := declaration | throwError "job projection must be a theorem"
  let counts := constantCounts theoremInfo.value
  for required in [``FormalProof4FHE.HasteBoots.NativeTerminalProjectionReceipts.produced_projection,
      ``FormalProof4FHE.HasteBoots.NativeSharedLookupGuard.guard_spec] do
    unless counts.getD required 0 = 1 do
      throwError "job projection must derive all powers and the caller's actual pulled query"
