module
import all FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.TermIndex' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.TermIndex

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.nativeTerm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.nativeTerm

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.arity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.arity

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.coefficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.coefficient

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.factorIndex' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.factorIndex

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.wireIndex' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.wireIndex

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.indices_wire' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.indices_wire

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.factorWord' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.factorWord

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.read_factor' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.read_factor

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.product_typed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.product_typed

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.termExpression' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.termExpression

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.expression' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.expression

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.term_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.term_product

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.applyTerm_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.applyTerm_at

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.applyTerm_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.applyTerm_field

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.terms_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.terms_field

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.nativeTerms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.nativeTerms

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.evaluate_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.evaluate_field

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.evaluate_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.evaluate_value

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.indices_wire
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.factorIndex,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.wireIndex]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.read_factor
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.read]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.product_typed
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.read_factor,
     ``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.mul_value]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.term_product
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.product_typed,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.indices_wire]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.applyTerm_at
    [``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.add_value]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.applyTerm_field
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.applyTerm_at,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.term_product]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.terms_field
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.applyTerm_field]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.evaluate_field
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.terms_field,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.nativeTerms,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.evaluate_spec]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.evaluate_value
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.evaluate_field,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.evaluate_spec]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.evaluate_value] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.expression,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress.Valid,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.AllDraws,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.Valid,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Trace,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized endpoint assumes an independent metadata, expression, polynomial, progress, tail-guard, authentication or security certificate"

namespace NativeGoldExpressionMeaningCases
open FormalProof4FHE.HasteBoots
open NativeGoldPackedExpressionMeaning
open NativeGoldPackedZeroWire (Row)
private def shape : NativeGoldPackedShape.Shape :=
  ⟨1,2,2,⟨[(2,⟨[0,1,0],by decide⟩),(3,⟨[1],by decide⟩)],by decide⟩⟩
private def factors : List Row := [⟨[2,3],by decide⟩,⟨[5,7],by decide⟩]
private theorem admitted : NativeGoldPackedShape.Admitted shape :=
  (NativeGoldPackedShape.admissible_iff shape).mp (by decide +kernel)
private theorem count : factors.length = shape.numFactors.val := by decide
private theorem widths : ∀ row ∈ factors, row.val.length = shape.width.val := by decide
example : arity shape ⟨0,by decide⟩ = 3 := by decide +kernel
example : (List.ofFn (factorIndex shape admitted ⟨0,by decide⟩)).map Fin.val = [0,1,0] := by decide +kernel
example : (List.ofFn (factorIndex shape admitted ⟨1,by decide⟩)).map Fin.val = [1] := by decide +kernel
example : NativeGoldPackedExpression.evaluate shape factors = some [55,147] := by decide +kernel
example : expression shape admitted factors count widths ⟨0,by decide⟩ = 55 := by decide +kernel
example : expression shape admitted factors count widths ⟨1,by decide⟩ = 147 := by decide +kernel
private def aliased : NativeGoldPackedShape.Shape :=
  {shape with terms := ⟨[(⟨18446744069414584323,by decide⟩,⟨[0,1,0],by decide⟩),(3,⟨[1],by decide⟩)],by decide⟩}
example : coefficient aliased ⟨0,by decide⟩ = coefficient shape ⟨0,by decide⟩ := by decide +kernel
example : NativeGoldPackedShape.shapeCodec.encode aliased ≠ NativeGoldPackedShape.shapeCodec.encode shape := by decide +kernel
private def different : NativeGoldPackedShape.Shape :=
  {shape with terms := ⟨[(2,⟨[1,0,1],by decide⟩),(3,⟨[1],by decide⟩)],by decide⟩}
example : NativeGoldPackedExpression.evaluate different factors = some [115,315] := by decide +kernel
end NativeGoldExpressionMeaningCases
