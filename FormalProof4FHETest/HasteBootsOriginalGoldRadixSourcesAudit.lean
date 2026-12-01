module
import all FormalProof4FHE.HasteBoots.OriginalGoldRadixSources
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.tables

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.comparison_tables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.comparison_tables

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.columns

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.slots

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.tuple_sources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.tuple_sources

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.public_member' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.public_member

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.nonmember' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.nonmember

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.comparison_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.comparison_failure

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.canonical_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.canonical_failure

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.digit_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.digit_failure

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
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.tables
    [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.logical, ``FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.linearSource, ``FormalProof4FHE.HasteBoots.GoldContextInput.bytes, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.source_width]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.comparison_tables
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.comparison_source, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.sourceAt]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.columns
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixComparisonOrigin.Record.model, ``FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.Spec.columns]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.slots
    [``FormalProof4FHE.HasteBoots.LookupOriginalSlots.Slots.ordered, ``FormalProof4FHE.HasteBoots.NativeGoldRadixComparisonOrigin.Record.model, ``FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.Spec.slots]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.tuple_sources
    [``FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.comparison_tables, ``FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.slots, ``FormalProof4FHE.HasteBoots.RadixLookupSources.tuple_comparisonRegistry]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.public_member
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.membership, ``FormalProof4FHE.HasteBoots.NativeGoldRadixComparisonOrigin.Record.model]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.nonmember
    [``FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.tuple_sources, ``FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.public_member, ``FormalProof4FHE.HasteBoots.LookupSourceFlattening.flatten_recover, ``FormalProof4FHE.HasteBoots.LookupReciprocalEnforcement.cells_address, ``FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.Spec.logical]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.comparison_failure
    [``FormalProof4FHE.HasteBoots.LookupExecutionJob.recover, ``FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.nonmember]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.canonical_failure
    [``FormalProof4FHE.HasteBoots.RadixCanonicity.failure_dichotomy, ``FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.count_enough, ``FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.comparison_failure]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.digit_failure
    [``FormalProof4FHE.HasteBoots.RadixCanonicity.digits_of_constraints, ``FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.count_enough, ``FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.comparison_failure]

namespace FormalProof4FHE.HasteBoots.OriginalRadixActiveCases
open scoped Matrix
private def request : NativeSharedLookupStatement.Request :=
  ⟨3,[],1,⟨[0,1,2],⟨3,by decide⟩⟩⟩
private def sources (column : Fin 3) (_ : MatrixFold.Cube 0) (lane : Fin 4) : NativeFields.Goldilocks :=
  (10*column.val+lane.val : ℕ)

private def activeValues : List (List ℕ) :=
  List.ofFn (fun position => List.ofFn (fun column : Fin 3 =>
    (LookupTupleTest.tuples (padding := 1) request (by decide) (by decide) sources position column).val))

-- Lane three is outside the active prefix although it is a real packed lane.
example : activeValues = [[0,10,20],[1,11,21],[2,12,22]] := by decide +kernel
example : [3,13,23] ∉ activeValues := by decide +kernel

-- An out-of-range digit can carry a radix while preserving the integer sum.
-- Thus weighted reconstruction alone cannot replace digit canonicity.
private def carried (_ : MatrixFold.Cube 0) (_ : Fin 1) : Fin 6 → ZMod 7 := ![4,4,0,0,0,0]
example : RadixCanonicity.CanonicalAt (d := 2) 7 4 (fun factor cell lane => carried cell lane factor) () 0 ∧
    (carried () 0 (DecompositionLinear.digit (d := 2) ⟨0,by decide⟩)).val ≠
      (carried () 0 (DecompositionLinear.input (d := 2))).val / 4^0 % 4 ∧
    ![(4 : ZMod 7),0,0] ∉ RadixCanonicity.table 7 4 2 := by
  refine ⟨?_,by decide +kernel,?_⟩
  · norm_num [RadixCanonicity.CanonicalAt,RadixCanonicity.value,carried,DecompositionLinear.digit,
      DecompositionLinear.input,Fin.sum_univ_succ]
  · intro member
    have small := (RadixCanonicity.table_values (p := 7) (radix := 4) (bound := 2) (by decide) (by decide) (4 : ZMod 7) 0 0 member).1
    exact (by decide +kernel : ¬(4 : ZMod 7).val < 4) small
end FormalProof4FHE.HasteBoots.OriginalRadixActiveCases
