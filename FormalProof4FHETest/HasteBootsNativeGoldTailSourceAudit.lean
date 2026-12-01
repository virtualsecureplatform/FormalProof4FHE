module
import all FormalProof4FHE.HasteBoots.NativeGoldTailSource
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldAccumulatorWireAudit
import all FormalProof4FHETest.HasteBootsNativeGoldExtractionObligationsAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldTailSource.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldTailSource.extend

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldTailSource.extend_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldTailSource.extend_index

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldTailSource.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldTailSource.step

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldTailSource.fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldTailSource.fold

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldTailSource.tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldTailSource.tables

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldTailSource.fold_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldTailSource.fold_append

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldTailSource.tables_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldTailSource.tables_cons

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldTailSource.tables_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldTailSource.tables_append

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldTailSource.step_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldTailSource.step_cube

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldTailSource.fold_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldTailSource.fold_cube

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldTailSource.query_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldTailSource.query_fold

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldTailSource.evaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldTailSource.evaluation

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldTailSource.query_extend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldTailSource.query_extend

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldTailSource.sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldTailSource.sum

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldTailSource.Truth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldTailSource.Truth

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldTailSource.roundTables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldTailSource.roundTables

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldTailSource.truth_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldTailSource.truth_single

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldTailSource.sum_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldTailSource.sum_zero

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldTailSource.sum_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldTailSource.sum_succ

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldTailSource.sum_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldTailSource.sum_step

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldTailSource.step
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedMeaning.pairValue]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldTailSource.fold_append
    [``FormalProof4FHE.HasteBoots.NativeGoldTailSource.step]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldTailSource.tables_append
    [``FormalProof4FHE.HasteBoots.NativeGoldTailSource.fold_append]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldTailSource.fold_cube
    [``FormalProof4FHE.HasteBoots.NativeGoldTailSource.step_cube]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldTailSource.query_fold
    [``FormalProof4FHE.HasteBoots.NativeGoldTailSource.step_cube]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldTailSource.evaluation
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery.evaluation,
     ``FormalProof4FHE.HasteBoots.NativeGoldTailSource.query_fold]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldTailSource.query_extend
    [``FormalProof4FHE.HasteBoots.NativeGoldTailSource.query_fold,
     ``FormalProof4FHE.HasteBoots.NativeGoldTailSource.extend_index]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldTailSource.sum
    [``FormalProof4FHE.HasteBoots.PackedSumcheckExecution.sum,
     ``FormalProof4FHE.HasteBoots.FlatMatrixFold.index]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldTailSource.sum_step
    [``FormalProof4FHE.HasteBoots.PackedSumcheckRound.polynomial_fold]

namespace NativeGoldTailSourceCases
open FormalProof4FHE.HasteBoots
open NativeGoldKeySwitchExtractionCases (query)
open NativeGoldTailSource
private def source : ℕ → Fin 4 → NativeFields.Goldilocks :=
  fun position lane => (4*position+lane.val : ℕ)
example : List.ofFn (fold 4 (query 1) source 0) = [4,5,6,7] := by decide +kernel
example : List.ofFn (fold 4 (query 1).reverse source 0) = [16,17,18,19] := by decide +kernel
example : List.ofFn (fold 4 [] source 0) = [0,1,2,3] := by decide +kernel
private def finite : MatrixFold.Cube 1 → Fin 1 → NativeFields.Goldilocks := fun cell _ => if cell.1 then 9 else 7
example : List.ofFn (extend 1 1 finite 1) = [9] ∧ List.ofFn (extend 1 1 finite 2) = [0] := by decide +kernel
example : List.ofFn (fold 2 NativeGoldAccumulatorCases.base (NativeGoldPackedMeaning.value NativeGoldAccumulatorCases.table) 0) ≠
    List.ofFn (fold 2 NativeGoldAccumulatorCases.base.reverse (NativeGoldPackedMeaning.value NativeGoldAccumulatorCases.table) 0) := by decide +kernel
end NativeGoldTailSourceCases
