module
import all FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldAccumulatorWireAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery.loop_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery.loop_valid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery.domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery.domain

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery.query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery.query

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery.query_list' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery.query_list

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery.query_fold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery.query_fold

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery.evaluation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery.evaluation

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery.packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery.packed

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery.loop_valid
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedFold.fold_spec]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery.domain
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery.loop_valid]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery.query
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedMeaning.pairValue]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery.query_fold
    [``FormalProof4FHE.HasteBoots.PackedSumcheckSubclaim.Query.fold_eq_list,
     ``FormalProof4FHE.HasteBoots.PackedSumcheckSubclaim.Query.index_cubeEquiv,
     ``FormalProof4FHE.HasteBoots.FlatMatrixFold.foldAll_eq_cube]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery.evaluation
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery.domain,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedMeaning.evaluate_value,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery.query_fold]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery.packed
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery.domain,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPacking.source_eq,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPacking.source_eq_native,
     ``FormalProof4FHE.HasteBoots.QueryReindex.fold]

namespace NativeGoldFoldQueryCases
open FormalProof4FHE.HasteBoots
open NativeGoldAccumulatorCases
open NativeGoldPackedFoldQuery
example : (NativeGoldPackedFold.evaluate table base).isSome = true := by decide +kernel
example : (NativeGoldPackedFold.evaluate table base).map (List.map NativeFieldRepresentation.goldCanonical) ≠
    (NativeGoldPackedFold.evaluate table base.reverse).map (List.map NativeFieldRepresentation.goldCanonical) := by decide +kernel
example : NativeGoldPackedFold.evaluate table base.tail = none := by decide +kernel
private def broken : NativeGoldCoefficientsQuery.Pair := ⟨⟨2,[1,0,0]⟩,⟨2,[0,0,0,0]⟩⟩
example : NativeGoldPackedFold.evaluate table (broken::base.tail) = none := by decide +kernel
private def lazy : List NativeFieldRepresentation.GoldWord := [1,⟨NativeFields.goldilocksModulus+2,by decide⟩]
example : NativeGoldPackedFold.evaluate ⟨0,2,lazy⟩ [] = some lazy := by decide +kernel
example : List.ofFn ((query 2 []).fold (fun _ lane => NativeFieldRepresentation.goldValue (lazy[lane.val]?.getD 0))) =
    ([1,2] : List NativeFields.Goldilocks) := by decide +kernel
end NativeGoldFoldQueryCases
