module
import all FormalProof4FHE.HasteBoots.NativeGoldLinearFieldCheck
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldLinearWireAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearFieldCheck.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearFieldCheck.value

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearFieldCheck.value_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearFieldCheck.value_row

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearFieldCheck.checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearFieldCheck.checked

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearFieldCheck.evaluate_indices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearFieldCheck.evaluate_indices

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearFieldCheck.value
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearWire.Proof.values, ``FormalProof4FHE.HasteBoots.NativeFieldRepresentation.goldValue]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearFieldCheck.value_row
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearFieldCheck.value]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearFieldCheck.checked
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearWire.check_field, ``FormalProof4FHE.HasteBoots.NativeGoldLinearFieldCheck.value]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearFieldCheck.evaluate_indices
    [``FormalProof4FHE.HasteBoots.PackedLinear.evaluate]

namespace OriginalLinearFieldCases
open FormalProof4FHE.HasteBoots
private def missing : NativeGoldLinearWire.Relations := ⟨[⟨[(0,1)],by decide⟩],by decide⟩

-- The analysis getter's default is zero, but even a zero coefficient does
-- not let a missing native row pass its mandatory read.
example : (NativeGoldLinearFieldCheck.value NativeGoldLinearCases.proof 1 0).val = 0 ∧
    NativeGoldLinearWire.check 2 missing NativeGoldLinearCases.proof = false := by decide +kernel
example : let short := { NativeGoldLinearCases.proof with values := ⟨[NativeGoldLinearCases.zeroRow,⟨[0],by decide⟩],by decide⟩ }
    (NativeGoldLinearFieldCheck.value short 1 1).val = 0 ∧
    NativeGoldLinearWire.check 2 NativeGoldLinearCases.relations short = false := by decide +kernel

-- Zero coefficients and repeated addresses survive the field interpretation
-- in their original order; lazy zero is not removed from the relation bytes.
private def repeated : NativeGoldLinearWire.Relations :=
  ⟨[⟨[(1,0),(⟨18446744069414584321,by decide⟩,0),(⟨18446744069414584320,by decide⟩,0)],by decide⟩],by decide⟩
example : let values := { NativeGoldLinearCases.proof with values := ⟨[⟨[7,11],by decide⟩],by decide⟩ }
    (NativeGoldLinearWire.check 2 repeated values,
      (NativeGoldRadixLayout.relationValues repeated).map (List.map (fun term => (term.1.val,term.2)))) =
    (true,[[(1,0),(0,0),(18446744069414584320,0)]]) := by decide +kernel
end OriginalLinearFieldCases
