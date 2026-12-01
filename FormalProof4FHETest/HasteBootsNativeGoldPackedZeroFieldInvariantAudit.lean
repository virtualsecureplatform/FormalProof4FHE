module
import all FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.fieldPhase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.fieldPhase

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.FieldValid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.FieldValid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.AllDraws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.AllDraws

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.Valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.Valid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.field_initial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.field_initial

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.field_execute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.field_execute

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.drive_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.drive_valid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.initial_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.initial_valid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.tick_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.tick_valid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.execute_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.execute_valid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.initialized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.initialized

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.completed_draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.completed_draw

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.FieldValid
    [``FormalProof4FHE.HasteBoots.NativePrimeRequest.phase,
     ``FormalProof4FHE.HasteBoots.NativeFieldVector.ValuesValid,
     ``FormalProof4FHE.HasteBoots.NativeFieldVector.Retains,
     ``FormalProof4FHE.HasteBoots.NativeTranscript.Coherent]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.field_execute
    [``FormalProof4FHE.HasteBoots.NativeFieldVector.count_invariant,
     ``FormalProof4FHE.HasteBoots.NativeFieldVector.header_preserved,
     ``FormalProof4FHE.HasteBoots.NativeFieldVector.retains,
     ``FormalProof4FHE.HasteBoots.NativeFieldVector.coherent]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.drive_valid
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.field_execute,
     ``FormalProof4FHE.HasteBoots.NativeFieldVector.finishExecute]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.tick_valid
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.field_initial,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.drive_valid]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.execute_valid,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.initial_valid]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.completed_draw
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.initialized,
     ``FormalProof4FHE.HasteBoots.NativePrimeRequest.goldWord_exact]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.initialized, ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.completed_draw] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial,`FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.FieldValid,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.Valid,
              `FormalProof4FHE.HasteBoots.PackedPublicEquality.evaluatePublic,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "native initialized endpoint assumes an independent polynomial, field-history or security certificate"
