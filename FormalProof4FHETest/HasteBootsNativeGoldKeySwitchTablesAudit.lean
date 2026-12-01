module
import all FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTables
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit
import all FormalProof4FHETest.HasteBootsNativeGoldKeySwitchWireAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTables.checked' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTables.checked

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTables.input' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTables.input

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTables.extraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTables.extraction

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTables.checked_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTables.checked_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTables.input_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTables.input_spec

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTables.input
    [``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.neg,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTables.checked]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTables.extraction
    [``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.neg,
     ``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.sub,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.lut,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTables.checked]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTables.checked
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedFold.validate]

namespace NativeGoldKeySwitchTableCases
open FormalProof4FHE.HasteBoots
open NativeGoldKeySwitchCases
open NativeGoldKeySwitchTables
private def smallParameters : NativeGoldKeySwitchWire.Parameters := fun i =>
  {parameters i with numVariables := if i.val = 5 then 5 else 3,leftVariables := 1}
private def accumulator : NativeLookupRequestWire.Row := ⟨List.replicate 32 7,by decide⟩
private def output : NativeLookupRequestWire.Row :=
  ⟨(List.range 11).map (fun i => if i = 0 then 0 else NativeGoldArithmetic.neg (NativePrimeRequest.goldWord (16-i))),by decide⟩
private def small : NativeGoldKeySwitchWire.Input :=
  ⟨smallParameters,⟨⟨16,11,5,1⟩,NativeGoldPbsEntryCases.digest,NativeGoldPbsEntryCases.roots 13⟩,accumulator,output,
    NativeGoldArithmetic.add (NativeGoldArithmetic.add 16 7) NativeGoldPbsPublicInputs.low,proof⟩
example : (input small).map NativeGoldPackedFold.Table.values = some (List.replicate 32 (NativeGoldArithmetic.neg 7)) := by decide +kernel
example : (extraction small).map (fun t => t.1.values.map NativeFieldRepresentation.goldCanonical) =
    some ([1] ++ List.replicate 5 0 ++ List.replicate 11 1 ++ List.replicate 15 0) := by decide +kernel
example : (extraction small).map (fun t => t.2.values.map NativeFieldRepresentation.goldCanonical) =
    some ([0] ++ List.replicate 5 0 ++ (List.range 11).map (fun i => i+6) ++ List.replicate 15 0) := by decide +kernel
example : (extraction {small with outputA := ⟨[],by decide⟩}).isNone = true := by decide +kernel
example : (input {small with accumulator := ⟨[],by decide⟩}).isNone = true := by decide +kernel
example (table : NativeGoldPackedFold.Table) (computed : input NativeGoldKeySwitchCases.input = some table) : table.values.length = 2048 := by
  have valid := NativeGoldPackedFold.validate_iff table |>.mp (input_spec _ _ computed).2.2.2.2
  have fields := input_spec _ _ computed
  rw [valid.2.2.2,fields.2.2.1,fields.2.2.2.1]
  rfl
end NativeGoldKeySwitchTableCases
