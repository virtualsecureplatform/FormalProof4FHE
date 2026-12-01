module
import all FormalProof4FHE.HasteBoots.NativeGoldPackedBatchUpdate
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedBatchUpdate.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedBatchUpdate.evaluate

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedBatchUpdate.update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedBatchUpdate.update

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedBatchUpdate.update_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedBatchUpdate.update_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedBatchUpdate.update_related' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedBatchUpdate.update_related

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedBatchUpdate.evaluate_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedBatchUpdate.evaluate_value

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedBatchUpdate.evaluate_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedBatchUpdate.evaluate_complete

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

/-- Inspect generated recursion, private algebra helpers and proof fields. -/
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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedBatchUpdate.evaluate
    [``List.mapM,
     ``FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.interpolate]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedBatchUpdate.update
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedBatchUpdate.evaluate]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedBatchUpdate.update_related
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedBatchUpdate.update]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedBatchUpdate.evaluate_value
    [``FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.interpolate_polynomial,
     ``FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.mapM_project]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedBatchUpdate.evaluate_complete
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedBatchUpdate.evaluate_value]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldPackedBatchUpdate.evaluate_value, ``FormalProof4FHE.HasteBoots.NativeGoldPackedBatchUpdate.evaluate_complete] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial,`FormalProof4FHE.HasteBoots.NativeGoldPackedMeaning.pairValue,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target,
              `FormalProof4FHE.HasteBoots.NativeGoldBatchCalibration.Matches] do
            unless counts.getD forbidden 0 = 0 do
              throwError "native packed endpoint assumes a polynomial, semantic pair equality or security admission"

namespace NativeGoldPackedBatchUpdateCases
open FormalProof4FHE.HasteBoots
open NativeGoldPackedBatchUpdate
open NativeGoldPackedZeroWire (Row)
private def message : Row := ⟨[7,9],by decide⟩
private def bad : Row := ⟨[],by decide⟩
example : evaluate message [0,1] = some [7,9] := by decide +kernel
example : evaluate bad [0] = none := by decide +kernel
example : evaluate bad [] = some [] := by decide +kernel
example : update [[0],[5,6]] [message] [0] = some [[7],[5,6]] := by decide +kernel
example : update [] [bad] [0] = some [] := by decide +kernel
example : update [[0]] [message,bad] [1] = some [[9]] := by decide +kernel
example : update [[1],[2]] [] [0] = some [[1],[2]] := by decide +kernel
end NativeGoldPackedBatchUpdateCases
