module
import all FormalProof4FHE.HasteBoots.NativeGoldKeySwitchLayout
import all Init.Data.String.Defs
import Lean
import FormalProof4FHE.HasteBoots.NativeGoldNandBias
import all FormalProof4FHETest.HasteBootsNativeGoldKeySwitchTablesAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchLayout.Facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchLayout.Facts

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchLayout.constructed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchLayout.constructed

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchLayout.constructed
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.extraction_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.fold_lengths,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.fold_preserves,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.fold_selected,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTables.checked_spec]

namespace NativeGoldKeySwitchLayoutCases
open FormalProof4FHE.HasteBoots
open NativeGoldKeySwitchTableCases
private def tables : NativeGoldPackedFold.Table × NativeGoldPackedFold.Table :=
  (NativeGoldKeySwitchTables.extraction small).getD (⟨0,1,[]⟩,⟨0,1,[]⟩)
private theorem made : NativeGoldKeySwitchTables.extraction small = some tables := by decide +kernel
example : NativeGoldKeySwitchLayout.Facts small tables NativeGoldPbsPublicInputs.low := by
  obtain ⟨bias,lut,lutAt,biasAt,facts⟩ := NativeGoldKeySwitchLayout.constructed small tables (by decide) made
  have same := (NativeGoldNandBias.value _ _ _ (by decide) lutAt biasAt).1
  simpa only [same] using facts
example : tables.1.values[6]? = some 1 ∧ tables.2.values[6]? = some 6 := by decide +kernel
example : tables.1.values[5]? = some 0 ∧ tables.2.values[5]? = some 0 := by decide +kernel
example : tables.1.values[17]? = some 0 ∧ tables.2.values[17]? = some 0 := by decide +kernel
end NativeGoldKeySwitchLayoutCases
