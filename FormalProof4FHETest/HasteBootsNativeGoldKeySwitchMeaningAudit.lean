module
import all FormalProof4FHE.HasteBoots.NativeGoldKeySwitchMeaning
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldKeySwitchLayoutAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchMeaning.address' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchMeaning.address

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchMeaning.address_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchMeaning.address_bound

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchMeaning.cipher' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchMeaning.cipher

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchMeaning.output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchMeaning.output

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchMeaning.cipher_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchMeaning.cipher_at

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchMeaning.output_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchMeaning.output_at

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchMeaning.mask_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchMeaning.mask_eq

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchMeaning.target_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchMeaning.target_eq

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchMeaning.mask_eq
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchMeaning.cipher_at,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchLayout.Facts.selected,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchLayout.Facts.padding]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchMeaning.target_eq
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchMeaning.cipher_at,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchMeaning.output_at,
     ``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.neg_value,
     ``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.sub_value,
     ``FormalProof4FHE.HasteBoots.NativePBS.bias]

namespace NativeGoldKeySwitchMeaningCases
open FormalProof4FHE.HasteBoots
open NativeGoldKeySwitchMeaning
private def lazyWords : List NativeFieldRepresentation.GoldWord :=
  [⟨NativeFields.goldilocksModulus,by decide⟩,1,⟨NativeFields.goldilocksModulus+2,by decide⟩,3]
example : cipher 2 lazyWords (by decide) false 0 = 0 ∧ cipher 2 lazyWords (by decide) true 0 = 2 := by decide +kernel
open NativeGoldKeySwitchTableCases
open NativeGoldKeySwitchLayoutCases
private theorem layout : NativeGoldKeySwitchLayout.Facts small tables NativeGoldPbsPublicInputs.low := by
  obtain ⟨bias,lut,lutAt,biasAt,facts⟩ := NativeGoldKeySwitchLayout.constructed small tables (by decide) made
  have same := (NativeGoldNandBias.value _ _ _ (by decide) lutAt biasAt).1
  simpa only [same] using facts
example : cipher 16 tables.1.values layout.maskLength = KeySwitchExtraction.mask NativeFields.goldilocksModulus 16 11 := mask_eq _ _ _ layout
example : (output small (by decide)).mask ⟨1,by decide⟩ = -15 ∧ (output small (by decide)).mask ⟨10,by decide⟩ = -6 := by decide +kernel
example : NativeFieldRepresentation.goldValue small.outputB = 23+(NativeFields.goldilocksModulus/8 : ℕ) := by decide +kernel
end NativeGoldKeySwitchMeaningCases
