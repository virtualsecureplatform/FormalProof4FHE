module
import all FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPacking
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPacking.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPacking.bound

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPacking.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPacking.source

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPacking.index_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPacking.index_transport

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPacking.scalar_address' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPacking.scalar_address

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPacking.source_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPacking.source_eq

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPacking.source_eq_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPacking.source_eq_native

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPacking.scalar_address
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPacking.index_transport,
     ``FormalProof4FHE.HasteBoots.MonomialBitOrder.flat_append,
     ``FormalProof4FHE.HasteBoots.PackedAccumulatorTrace.polynomial_val]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPacking.source_eq
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPacking.scalar_address,
     ``FormalProof4FHE.HasteBoots.KeySwitchExtraction.pack,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchMeaning.cipher]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPacking.source_eq_native
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPacking.bound,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedMeaning.value]

namespace NativeGoldKeySwitchPackingCases
open FormalProof4FHE.HasteBoots
open NativeGoldKeySwitchPacking
private def words : List NativeFieldRepresentation.GoldWord := (List.range 8).map NativePrimeRequest.goldWord
example : source 1 1 words (by decide) (false,(false,())) 1 = 1 := by decide +kernel
example : source 1 1 words (by decide) (true,(false,())) 1 = 3 := by decide +kernel
example : source 1 1 words (by decide) (false,(true,())) 0 = 4 := by decide +kernel
example : source 1 1 words (by decide) (true,(true,())) 1 = 7 := by decide +kernel
example : source 0 1 [1,2,3,4] (by decide) (true,()) 1 = 4 := by decide +kernel
end NativeGoldKeySwitchPackingCases
