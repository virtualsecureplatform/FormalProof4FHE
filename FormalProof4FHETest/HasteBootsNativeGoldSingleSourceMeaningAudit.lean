module
import all FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsExtractedTableMeaningSmoke

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.query_ext' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.query_ext

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.native_fold_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.native_fold_source

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.fold_models' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.fold_models

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.claim_width' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.claim_width

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.claimed_words' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.claimed_words

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.View.cube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.View.cube

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.View.fold_cube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.View.fold_cube

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.View.wrong_value_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.View.wrong_value_iff

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.View.selected_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.View.selected_log

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.View.table_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.View.table_unique

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.View.cube_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.View.cube_unique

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.native_fold_source
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.query_ext,
     ``FormalProof4FHE.HasteBoots.QueryRectangularNativeMeaning.interpreted_list,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery.query_list,
     ``FormalProof4FHE.HasteBoots.QueryRectangularNativeMeaning.fold_source_arity]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.claim_width
    [``FormalProof4FHE.HasteBoots.SingleOpeningSamplingReceipt.ofPreparation,
     ``FormalProof4FHE.HasteBoots.NativeGoldPcsBinding.bound_check,
     ``FormalProof4FHE.HasteBoots.NativeGoldPcsBinding.check_iff]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.claimed_words
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.claim_width]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.View.cube
    [``FormalProof4FHE.HasteBoots.QueryReindex.source,
     ``FormalProof4FHE.HasteBoots.QueryRectangularNativeMeaning.source,
     ``FormalProof4FHE.HasteBoots.SingleOpeningExtractedTableMeaning.prepared_dimensions,
     ``FormalProof4FHE.HasteBoots.SingleOpeningRectangularAcceptance.View.table]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.View.fold_cube
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.native_fold_source,
     ``FormalProof4FHE.HasteBoots.QueryNativeInterpretationComplete.prepared,
     ``FormalProof4FHE.HasteBoots.SingleOpeningExtractedTableMeaning.prepared_dimensions]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.View.wrong_value_iff
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.View.fold_cube,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.claimed_words]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.View.selected_log
    [``FormalProof4FHE.HasteBoots.SourceHistoryOwnerLog.of_snapshot,
     ``FormalProof4FHE.HasteBoots.SingleOpeningRectangularAcceptance.View.snapshots,
     ``FormalProof4FHE.HasteBoots.NativeGoldPcsOpeningChecks.prepared_parameters]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.View.table_unique
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.View.selected_log,
     ``FormalProof4FHE.HasteBoots.SingleOpeningRectangularAcceptance.View.hashed]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.View.cube_unique
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning.View.table_unique]

namespace NativeGoldSingleSourceMeaningCases
open FormalProof4FHE.HasteBoots
open ExtractedTableMeaningSmoke
open NativeGoldSingleSourceMeaning
open scoped Matrix
-- Dense noncommuting matrices detect both query order and lane order.
example : (NativeGoldPackedFoldQuery.query 3 raw.models).fold
    (QueryRectangularNativeMeaning.source parameters 1 rfl table) = ![0,1,0] := by
  funext lane
  fin_cases lane <;> decide +kernel
example : (NativeGoldPackedFoldQuery.query 3 reversed.models).fold
    (QueryRectangularNativeMeaning.source parameters 1 rfl table) = 0 := by decide +kernel
example : (NativeGoldPackedFoldQuery.query 3 raw.models).fold
    (QueryRectangularNativeMeaning.source parameters 1 rfl table) =
    matrixEvaluation (SingleOpeningFixedResponseData.left parameters raw)
      (SingleOpeningFixedResponseData.right parameters raw) table :=
  native_fold_source parameters raw 1 rfl rfl rfl query read table
-- The empty query preserves all lanes in the sole actual source cell.
example : (NativeGoldPackedFoldQuery.query 3 raw0.models).fold
    (QueryRectangularNativeMeaning.source parameters0 0 rfl table0) = ![2,3,4] := by
  funext lane
  fin_cases lane <;> decide +kernel
-- Actual preparation, rather than a separate width certificate, binds raw claims.
example : List.ofFn (SingleOpeningRectangularData.claimed SingleSelectedSmoke.ctx) =
    SingleSelectedSmoke.ctx.claimed.val.map NativeFieldRepresentation.goldValue :=
  claimed_words _ _ _ SingleSelectedSmoke.prepared
example : SingleOpeningRectangularData.claimed {SingleSelectedSmoke.ctx with claimed := aliasRow} = ![1,0,0] := by
  funext lane
  fin_cases lane <;> decide +kernel
example : aliasRow.val[0]?.map Fin.val = some (NativeFields.goldilocksModulus+1) := by decide +kernel
end NativeGoldSingleSourceMeaningCases
