module
import all FormalProof4FHE.HasteBoots.NativeGoldSingleFirstTailSource
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldSingleFirstDataAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleFirstTailSource.reduced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleFirstTailSource.reduced

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleFirstTailSource.reduced_cube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleFirstTailSource.reduced_cube

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleFirstTailSource.first_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleFirstTailSource.first_sum

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleFirstTailSource.Terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleFirstTailSource.Terminal

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleFirstTailSource.round_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleFirstTailSource.round_count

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleFirstTailSource.reduced
    [``FormalProof4FHE.HasteBoots.NativeGoldTailSource.step,
     ``FormalProof4FHE.HasteBoots.NativeGoldTailSource.extend,
     ``FormalProof4FHE.HasteBoots.PackedPublicEquality.mixedTable,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleFirstMeaning.equalityPoints,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.mixingValue]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleFirstTailSource.first_sum
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleFirstTailSource.reduced_cube]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleFirstTailSource.round_count
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroReturned.returned]

namespace NativeGoldFirstTailSourceCases
open FormalProof4FHE.HasteBoots
open NativeGoldFirstCases
open NativeFields (Goldilocks)
open scoped BigOperators
private def mixing := NativeGoldPackedFirstReduction.mixingValue 2 machine.inner.state.mixing (by decide +kernel)
private def points : Fin 2 → Fin 0 → Goldilocks := fun _ => Fin.elim0
private noncomputable def equality := PackedPublicEquality.mixedTable points mixing
example : List.ofFn (equality ()) = [0,0] := by
  have same : equality () = fun lane => ∑ point, mixing lane point := by
    funext lane
    change (∑ point, mixing lane point * PackedEqualityCube.weight (points point) ()) = _
    apply Finset.sum_congr rfl
    intro point _
    exact (congrArg (fun scalar : Goldilocks => mixing lane point * scalar)
      (PackedEqualityCube.weight_zero (points point) ())).trans (mul_one _)
  rw [same]
  decide +kernel
example : List.ofFn (NativeGoldTailSource.extend 2 0 equality 1) = [0,0] := by decide +kernel
example : machine.inner.rounds.length = 0 ∧ machine.inner.state.expected.map (List.map NativeFieldRepresentation.goldValue) = [[0,0]] := by decide +kernel
end NativeGoldFirstTailSourceCases
