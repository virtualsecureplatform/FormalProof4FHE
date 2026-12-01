module
import all FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant.PreparedValid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant.PreparedValid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant.initial_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant.initial_valid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant.prepare_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant.prepare_valid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant.tick_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant.tick_valid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant.execute_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant.execute_valid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant.initialized

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant.completed_draw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant.completed_draw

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant.prepare_valid
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.Valid]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant.tick_valid
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant.prepare_valid,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.field_initial,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.drive_valid]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant.execute_valid,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant.initial_valid]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant.completed_draw
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant.initialized,
     ``FormalProof4FHE.HasteBoots.NativePrimeRequest.goldWord_exact]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant.initialized, ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant.completed_draw] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress.Valid,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.AllDraws,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Trace,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "single initialized endpoint assumes an independent geometry, progress, draw, polynomial, authentication or security certificate"
