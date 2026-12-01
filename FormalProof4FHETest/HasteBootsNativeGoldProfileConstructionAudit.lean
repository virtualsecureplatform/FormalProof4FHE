module
import all FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.fragmented' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.fragmented

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.roleValid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.roleValid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.atomicValid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.atomicValid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.packingValid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.packingValid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.fragmentsValid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.fragmentsValid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.basisProducts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.basisProducts

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.merkleSuite' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.merkleSuite

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.transcriptSuite' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.transcriptSuite

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.description' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.description

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.build

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.fieldValid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.fieldValid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.build_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.build_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.description_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.description_field

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.constructed_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.constructed_field

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.basis_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.basis_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.basis_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.basis_small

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.description
    [``FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.basisProducts,
     ``FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.merkleSuite,
     ``FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.transcriptSuite]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.basisProducts
    [``FormalProof4FHE.HasteBoots.NativeGoldProfileBasis.products,
     ``FormalProof4FHE.HasteBoots.NativeGoldProfileWire.widen]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.build
    [``FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.atomicValid,
     ``FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.packingValid,
     ``FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.roleValid,
     ``FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.fragmentsValid]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.basis_small
    [``FormalProof4FHE.HasteBoots.NativeGoldProfileBasis.products_small]

namespace NativeGoldProfileCases
open FormalProof4FHE.HasteBoots
open NativeGoldProfileConstruction
private def specification : ClassicalGoldDescriptor.Specification :=
  ⟨.brakedown,![⟨19,4,544,some 9,some 4⟩,⟨21,3,544,some 10,some 4⟩,
    ⟨9,4,544,some 4,some 4⟩,⟨11,3,544,some 5,some 4⟩],2,none⟩
private def profile := description specification
example : (build specification).isOk = true := by decide +kernel
example : fieldValid profile = true := by decide +kernel
example : basisProducts.val.map Fin.val = NativeGoldProfileBasis.products.val.map Fin.val := by decide +kernel
example : (build {specification with blowup := 1}).isOk = false := by decide +kernel
example : (build {specification with roles := (Function.update specification.roles 1
    {specification.roles 1 with width := 2})}).isOk = false := by decide +kernel
example : (build {specification with roles := (Function.update specification.roles 0
    {specification.roles 0 with queries := 1152921504606846976})}).isOk = false := by decide +kernel
example : (build {specification with roles := (Function.update specification.roles 2
    {specification.roles 2 with leftVariables := none})}).isOk = false := by decide +kernel
example : (build {specification with roles := (Function.update specification.roles 0
    {specification.roles 0 with numVariables := 63})}).isOk = false := by decide +kernel
example : (build {specification with fragmentVariables := some 1}).isOk = false := by decide +kernel
end NativeGoldProfileCases
