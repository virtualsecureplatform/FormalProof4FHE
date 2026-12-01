module
import all FormalProof4FHE.HasteBoots.NativeGoldPackedExpression
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.read' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.read

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.product

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.applyTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.applyTerm

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.terms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.terms

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.dimensions' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.dimensions

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.evaluate

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.dimensions_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.dimensions_iff

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.applyTerm_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.applyTerm_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.terms_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.terms_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.evaluate_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.evaluate_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.product_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.product_value

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.applyTerm_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.applyTerm_value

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.product
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.read,
     ``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.mul]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.applyTerm
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.product,
     ``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.add]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.evaluate
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.validate,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.dimensions,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.terms]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.evaluate_spec
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.validate_iff,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.dimensions_iff,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.terms_length]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.product_value
    [``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.mul_value]
