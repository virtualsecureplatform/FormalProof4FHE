module
import all FormalProof4FHE.HasteBoots.NativeGoldProfileBasis
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileBasis.Word' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileBasis.Word

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileBasis.monomial' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileBasis.monomial

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileBasis.cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileBasis.cubic

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileBasis.coordinate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileBasis.coordinate

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileBasis.products' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileBasis.products

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileBasis.coordinate_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileBasis.coordinate_entry

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileBasis.coordinate_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileBasis.coordinate_small

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileBasis.coordinate_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileBasis.coordinate_field

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileBasis.products_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileBasis.products_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileBasis.products_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileBasis.products_small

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldProfileBasis.cubic
    [``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.add,
     ``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.sub,
     ``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.mul]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldProfileBasis.coordinate
    [``FormalProof4FHE.HasteBoots.NativeGoldProfileBasis.cubic,
     ``FormalProof4FHE.HasteBoots.NativeGoldProfileBasis.monomial,
     ``FormalProof4FHE.HasteBoots.NativeFieldRepresentation.goldCanonical]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldProfileBasis.coordinate_field
    [``FormalProof4FHE.HasteBoots.NativeGoldProfileBasis.coordinate_entry,
     ``FormalProof4FHE.HasteBoots.NativeExtensionDescriptor.canonical_entry]

namespace NativeGoldProfileBasisCases
open FormalProof4FHE.HasteBoots
open NativeGoldProfileBasis
example : products.val.map Fin.val = [1,0,0,0,1,0,0,0,1,0,1,0,0,0,1,7,0,0,0,0,1,7,0,0,0,7,0] := by decide +kernel
example : (coordinate 1 2 0).val = 7 := by decide +kernel
example : (coordinate 2 2 1).val = 7 := by decide +kernel
example : (coordinate 0 2 2).val = 1 := by decide +kernel
end NativeGoldProfileBasisCases
