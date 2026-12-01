module
import all FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.Buffers' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.Buffers

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.positions' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.positions

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.initial' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.initial

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.step

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.positions_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.positions_mem

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.step_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.step_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.fold_lengths' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.fold_lengths

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.fold_preserves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.fold_preserves

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.fold_retains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.fold_retains

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.fold_selected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.fold_selected

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.extraction_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.extraction_origin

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.step
    [``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.neg]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.fold_lengths
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.step_spec]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.fold_preserves
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.step_spec]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.fold_selected
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.fold_lengths,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.step_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.fold_retains]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.extraction_origin
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTables.extraction]

namespace NativeGoldKeySwitchWriteCases
open FormalProof4FHE.HasteBoots
open NativeGoldKeySwitchWrites
private def words : List NativeFieldRepresentation.GoldWord := [10,11,12,13]
private def before : Buffers := (List.replicate 8 0,List.replicate 8 0)
example : positions 4 = [1,2,3] ∧ positions 1 = [] ∧ positions 0 = [] := by decide +kernel
example : step 4 words before 4 = none := by decide +kernel
example : ([1,1,1].foldlM (step 4 words) before).map (fun b => (b.1[3]?,b.2[3]?)) = some (some 1,some (NativeGoldArithmetic.neg 11)) := by decide +kernel
example : ([1,2,3].foldlM (step 4 words) before).map (fun b => (b.1[0]?,b.1[4]?,b.2[7]?)) = some (some 0,some 0,some 0) := by decide +kernel
end NativeGoldKeySwitchWriteCases
