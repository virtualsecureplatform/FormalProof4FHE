module
import all FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.blend_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.blend_value

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.addVector_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.addVector_value

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.step_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.step_value

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.pointValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.pointValues

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.walk_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.walk_value

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.column_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.column_value

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.columnValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.columnValue

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.columns_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.columns_value

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.evaluate_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.evaluate_value

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.native_fold_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.native_fold_value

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.step_value
    [``FormalProof4FHE.HasteBoots.NativeGoldMatrixMeaning.apply_value,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.blend_value]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.walk_value
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.step_value,
     ``FormalProof4FHE.HasteBoots.PackedPublicEquality.evaluateSingle]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.column_value
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedMeaning.flatten_ofFn]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.columns_value
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.walk_value,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.column_value,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.addVector_value]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.evaluate_value
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.columns_value]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.native_fold_value
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.evaluate_value,
     ``FormalProof4FHE.HasteBoots.PackedPublicEquality.native_fold_eq_evaluatePublic]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.evaluate_value, ``FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.native_fold_value] do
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
