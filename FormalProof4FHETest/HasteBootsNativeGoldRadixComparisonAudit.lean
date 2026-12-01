module
import all FormalProof4FHE.HasteBoots.NativeGoldRadixComparison
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.count_enough' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.count_enough

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.modulus_digit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.modulus_digit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.rowValue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.rowValue

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.row_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.row_value

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.table_rows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.table_rows

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.Spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.Spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.request' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.request

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.publicRow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.publicRow

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.public_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.public_row

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.public_rows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.public_rows

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.membership' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.membership

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.values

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.count_enough
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.count_spec, ``FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.loop]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.modulus_digit
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.modulusDigit, ``FormalProof4FHE.HasteBoots.RadixCanonicity.modulusDigit]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.table_rows
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.modulus_digit, ``FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.row_value]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.request
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.request, ``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.comparisonTable_spec, ``FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.checked_spec, ``FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.table_rows]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.public_row
    [``FormalProof4FHE.HasteBoots.LookupTupleTest.publicRows, ``FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.rowValue]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.public_rows
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.public_row, ``FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.Spec.rows]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.membership
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.public_rows]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.values
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.membership, ``FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.count_enough, ``FormalProof4FHE.HasteBoots.RadixCanonicity.table_values]
  let counts := constants (← getConstInfo ``FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.Spec.mk).type
  for dependency in [``FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.count, ``FormalProof4FHE.HasteBoots.NativeLookupRequestWire.Request.sourceSlots, ``FormalProof4FHE.HasteBoots.RadixCanonicity.table] do
    unless counts.getD dependency 0 > 0 do
      throwError "comparison specification must retain native count, slots and dictionary"

namespace FormalProof4FHE.HasteBoots.NativeRadixComparisonCases
private def small : NativeGoldRadixBinding.Config := ⟨⟨2,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩

-- The modulus changes digit at the 32-bit boundary. Both sides matter for
-- incoming borrow: zero minus one borrows; three minus one does not.
example : (NativeGoldRadixBinding.count small).map Fin.val = some 32 := by decide +kernel
example : NativeGoldRadixConstruction.modulusDigit small 15 = 0 ∧
    NativeGoldRadixConstruction.modulusDigit small 16 = 3 := by decide +kernel
example : (NativeGoldRadixConstruction.tableRows small 15).map (fun row => row.val.map Fin.val) =
    [[0,0,0],[0,1,1],[1,0,1],[1,1,1],[2,0,1],[2,1,1],[3,0,1],[3,1,1]] := by decide +kernel
example : (NativeGoldRadixConstruction.tableRows small 16).map (fun row => row.val.map Fin.val) =
    [[0,0,0],[0,1,0],[1,0,0],[1,1,0],[2,0,0],[2,1,0],[3,0,0],[3,1,1]] := by decide +kernel
example : (NativeGoldRadixConstruction.request small 32 31).map (fun request => request.sourceSlots.val.map Fin.val) =
    some [31,63,64] := by decide +kernel
end FormalProof4FHE.HasteBoots.NativeRadixComparisonCases
