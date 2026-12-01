module
import all FormalProof4FHE.HasteBoots.NativeGoldCalibratedSourceBridge
import all FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldCalibratedSourceBridge.radius_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldCalibratedSourceBridge.radius_eq

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldCalibratedSourceBridge.word_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldCalibratedSourceBridge.word_eq

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldCalibratedSourceBridge.decoded_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldCalibratedSourceBridge.decoded_eq

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldCalibratedSourceBridge.logical_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldCalibratedSourceBridge.logical_eq

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldCalibratedSourceBridge.publicCube_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldCalibratedSourceBridge.publicCube_eq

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.origin
    [``FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldRoleConstruction.ofCalibrated]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.geometry
    [``FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.geometry,
     ``FormalProof4FHE.HasteBoots.NativeGoldRoleConstruction.ofCalibrated]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldCalibratedSourceBridge.radius_eq
    [``FormalProof4FHE.HasteBoots.NativeGoldBlockCodeMeaning.constructor_log, ``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.target]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldCalibratedSourceBridge.decoded_eq
    [``FormalProof4FHE.HasteBoots.NativeGoldCalibratedSourceBridge.radius_eq]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldCalibratedSourceBridge.logical_eq
    [``FormalProof4FHE.HasteBoots.NativeGoldCalibratedSourceBridge.decoded_eq]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldCalibratedSourceBridge.publicCube_eq
    [``FormalProof4FHE.HasteBoots.NativeGoldCalibratedSourceBridge.logical_eq, ``FormalProof4FHE.HasteBoots.NativeGoldConstructedSource.publicCube_eq_logical, ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.publicCube_eq_logical]
  for (name, arity) in [(``FormalProof4FHE.HasteBoots.ConstructedGoldRectangularSource.descriptor, 3),
      (``FormalProof4FHE.HasteBoots.ConstructedGoldRectangularSource.descriptor_tag, 3),
      (``FormalProof4FHE.HasteBoots.ConstructedGoldRectangularSource.descriptor_height, 3),
      (``FormalProof4FHE.HasteBoots.ConstructedGoldRectangularSource.descriptor_eq_of_role, 5)] do
    let declaration ← getConstInfo name
    let counts := constants declaration.type
    unless counts.getD ``FormalProof4FHE.HasteBoots.NativeGoldRoleConstruction.Bundle 0 > 0 &&
        counts.getD ``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.Bundle 0 == 0 &&
        counts.getD ``FormalProof4FHE.HasteBoots.ClassicalGoldDescriptor.admitted 0 == 0 do
      throwError "rectangular source interfaces must use construction receipts without calibrated admission"
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        unless arguments.size == arity do
          throwError "rectangular source interface gained an independent certificate"
