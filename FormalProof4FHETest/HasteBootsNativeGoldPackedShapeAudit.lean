module
import all FormalProof4FHE.HasteBoots.NativeGoldPackedShape
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Term' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Term

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedShape.shapeEquiv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedShape.shapeEquiv

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedShape.termCodec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedShape.termCodec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedShape.shapeCodec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedShape.shapeCodec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedShape.shape_encode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedShape.shape_encode

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedShape.shape_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedShape.shape_prefix

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedShape.shape_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedShape.shape_injective

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedShape.maxArity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedShape.maxArity

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedShape.roundDegree' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedShape.roundDegree

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedShape.admissible' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedShape.admissible

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedShape.admissible_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedShape.admissible_iff

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedShape.validate' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedShape.validate

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedShape.validate_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedShape.validate_iff

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedShape.arity_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedShape.arity_le

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedShape.arity_positive' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedShape.arity_positive

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedShape.interpolation_capacity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedShape.interpolation_capacity

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedShape.validated_degree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedShape.validated_degree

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
  | _ => throwError "packed native declaration has no inspectable body"

private def requires (name : Name) (dependencies : List Name) : CommandElabM Unit := do
  let mut counts := constants (← body name)
  let mut pending := counts.toList.map Prod.fst
  let mut visited : List Name := []
  while !pending.isEmpty do
    let some helper := pending.head? | break
    pending := pending.tail!
    if name.isPrefixOf helper && helper != name && !visited.contains helper then
      visited := helper :: visited
      let added := constants (← body helper)
      for (dependency, count) in added.toList do
        counts := counts.insert dependency (counts.getD dependency 0 + count)
        pending := dependency :: pending
  for dependency in dependencies do
    unless counts.getD dependency 0 > 0 do
      throwError "{name} must derive its result through {dependency}"

run_cmd do
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.admissible
    [``List.all,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.roundDegree,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Shape.terms]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.admissible_iff
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.admissible,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.validate
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.admissible,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.roundDegree]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.roundDegree
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.maxArity,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Shape.width]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.maxArity
    [``List.foldr,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Shape.terms]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.interpolation_capacity
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.validate_iff,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.arity_positive,
     ``FormalProof4FHE.HasteBoots.NativePackedInterpolation.interpolation_capacity]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.validated_degree
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.validate_iff,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.arity_positive]

namespace NativeGoldPackedShapeCases
open FormalProof4FHE.HasteBoots
open NativeGoldPackedShape
private def original : Shape := ⟨2,4,2,⟨[(1,⟨[0,1],by decide⟩)],by decide⟩⟩
example : validate original = some 14 := by decide +kernel
example : validate {original with width := 0} = none := by decide +kernel
example : validate {original with numVariables := 64} = none := by decide +kernel
example : validate {original with terms := ⟨[],by decide⟩} = none := by decide +kernel
example : validate {original with terms := ⟨[(1,⟨[],by decide⟩)],by decide⟩} = none := by decide +kernel
example : validate {original with terms := ⟨[(1,⟨[2],by decide⟩)],by decide⟩} = none := by decide +kernel
example : validate {original with terms := ⟨[(1,⟨[1,1],by decide⟩)],by decide⟩} = some 14 := by decide +kernel
example : validate {original with width := ⟨2^63,by decide⟩} = none := by decide +kernel
end NativeGoldPackedShapeCases
