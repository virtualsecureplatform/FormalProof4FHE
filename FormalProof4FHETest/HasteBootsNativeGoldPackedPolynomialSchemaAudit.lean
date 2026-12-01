module
import all FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.arity_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.arity_bound

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.node_capacity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.node_capacity

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.nodes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.nodes

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.reduced_layout' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.reduced_layout

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.reduced_arity_bound' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.reduced_arity_bound

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.first_degree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.first_degree

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.tail_degree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.tail_degree

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.metadata_schema' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.metadata_schema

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.node_capacity
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.interpolation_capacity,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.validated_degree]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.reduced_layout
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.reduced_spec]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.reduced_arity_bound
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.reduced_layout,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.arity_bound]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.first_degree
    [``FormalProof4FHE.HasteBoots.PackedZeroFirst.polynomial_degree,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.arity_bound]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.tail_degree
    [``FormalProof4FHE.HasteBoots.PackedSumcheckRound.polynomial_degree,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.reduced_arity_bound,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.reduced_spec]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.metadata_schema
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.metadata_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.validate_iff,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.node_capacity]

namespace NativeGoldPolynomialSchemaCases
open FormalProof4FHE.HasteBoots
private def shape : NativeGoldPackedShape.Shape :=
  ⟨1,2,2,⟨[(2,⟨[0,1,0],by decide⟩),(3,⟨[1],by decide⟩)],by decide⟩⟩
example : (NativeGoldPackedZeroPreflight.metadata shape).map
    (fun info => (info.degree,info.tailDegree)) = some (9,12) := by decide +kernel
example : (NativeGoldPackedZeroPreflight.metadata shape).map
    (fun info => (info.reduced.numVariables.val,info.reduced.numFactors.val)) = some (0,3) := by decide +kernel
example : (NativeGoldPackedZeroPreflight.metadata shape).map
    (fun info => info.reduced.terms.val.map (fun term => (term.1.val,term.2.val.map Fin.val))) =
    some [(2,[0,1,0,2]),(3,[1,2])] := by decide +kernel
private def tooLarge : NativeGoldPackedShape.Shape :=
  {shape with terms := ⟨[(2,⟨[0,2,0],by decide⟩)],by decide⟩}
example : NativeGoldPackedZeroPreflight.metadata tooLarge = none := by decide +kernel
private def extraVariable := {shape with numVariables := 2}
example : (NativeGoldPackedZeroPreflight.metadata extraVariable).map
    (fun info => (info.degree,info.tailDegree,info.reduced.numVariables.val)) = some (9,12,1) := by decide +kernel
end NativeGoldPolynomialSchemaCases
