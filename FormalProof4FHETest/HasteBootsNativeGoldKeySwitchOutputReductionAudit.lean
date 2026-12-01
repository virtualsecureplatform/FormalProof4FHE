module
import all FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldKeySwitchLayoutAudit
import all FormalProof4FHETest.HasteBootsNativeGoldKeySwitchExtractionAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction.flat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction.flat

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction.flat_address' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction.flat_address

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction.cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction.cell

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction.cell_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction.cell_at

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction.extraction_of_cells' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction.extraction_of_cells

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction.wrong_output_false_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction.wrong_output_false_cell

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction.wrong_canonical_output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction.wrong_canonical_output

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction.cell
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction.flat,
     ``FormalProof4FHE.HasteBoots.NativeFieldRepresentation.goldValue]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction.cell_at
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction.flat_address]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction.extraction_of_cells
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.extraction_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchLayout.constructed,
     ``FormalProof4FHE.HasteBoots.NativeGoldNandBias.value,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchMeaning.mask_eq,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchMeaning.target_eq,
     ``FormalProof4FHE.HasteBoots.KeySwitchExtraction.extraction_of_masked,
     ``FormalProof4FHE.HasteBoots.CanonicalKeySwitch.extract_of_constraints]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction.wrong_output_false_cell
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction.extraction_of_cells]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction.wrong_canonical_output
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction.wrong_output_false_cell,
     ``FormalProof4FHE.HasteBoots.CanonicalKeySwitch.switch,
     ``FormalProof4FHE.HasteBoots.CanonicalKeySwitch.increment]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction.wrong_canonical_output] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.NativeKeySwitch.product,
        `FormalProof4FHE.HasteBoots.NativeKeySwitch.Valid, `FormalProof4FHE.HasteBoots.NativePBS.evaluate] do
      unless counts.getD forbidden 0 = 0 do
        throwError "corrected extraction arithmetic must not use the frozen positive-mask switching evaluator"

namespace NativeGoldKeySwitchOutputReductionCases
open FormalProof4FHE.HasteBoots
open NativeGoldKeySwitchTableCases
open NativeGoldKeySwitchLayoutCases
open NativeGoldKeySwitchOutputReduction
private def increment : NativeBlindRotation.Cipher NativeFields.goldilocksModulus 16 :=
  fun half i => ((if half then 16 else 0)+i.val : ℕ)
private def tablesFor (input : NativeGoldKeySwitchWire.Input) :=
  (NativeGoldKeySwitchTables.extraction input).getD (⟨0,1,[]⟩,⟨0,1,[]⟩)
example : ∀ position, cell small tables increment position = some 0 := by decide +kernel
example : cell (NativeGoldKeySwitchExtractionCases.changeMask 1) (tablesFor (NativeGoldKeySwitchExtractionCases.changeMask 1)) increment ⟨15,by decide⟩ ≠ some 0 := by decide +kernel
example : cell {small with outputB := NativeGoldArithmetic.add small.outputB 1}
    (tablesFor {small with outputB := NativeGoldArithmetic.add small.outputB 1}) increment ⟨16,by decide⟩ ≠ some 0 := by decide +kernel
private def paddedIncrement : NativeBlindRotation.Cipher NativeFields.goldilocksModulus 16 :=
  fun half i => if half && (i.val == 1) then 999 else increment half i
example : ∀ position, cell small tables paddedIncrement position = some 0 := by decide +kernel
example : increment ≠ paddedIncrement := by
  intro same
  have different : increment true 1 ≠ paddedIncrement true 1 := by decide +kernel
  exact different (congrFun (congrFun same true) 1)
end NativeGoldKeySwitchOutputReductionCases
