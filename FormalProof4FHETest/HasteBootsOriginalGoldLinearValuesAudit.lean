module
import all FormalProof4FHE.HasteBoots.OriginalGoldLinearValues
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.Verified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.Verified

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.Values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.Values

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.index_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.index_value

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.all_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.all_values

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.Common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.Common

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.common

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.radix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.radix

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
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.Verified
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts.Record, ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.Correct, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.Covered]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.Values
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.Uniform, ``FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.Verified]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.index_value
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts.record, ``FormalProof4FHE.HasteBoots.NativeGoldPcsProgram.completed_origin, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts.accepted, ``FormalProof4FHE.HasteBoots.SingleOpeningSamplingReceipt.ofPreparation, ``FormalProof4FHE.HasteBoots.SingleOpeningPreparedChallenge.prepared_link, ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.truth_or_covered]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.all_values
    [``FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.index_value]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.common
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.program_origin, ``FormalProof4FHE.HasteBoots.NativeGoldLinearWire.binding_origin, ``FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.initialized, ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.query_read, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts.Record.query]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.radix
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.program_origin, ``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.assemble_spec, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptFrames.radix, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts.radix_log, ``FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.all_values, ``FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.common]
  let counts := constants (← getConstInfo ``FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.Common.mk).type
  for dependency in [``FormalProof4FHE.HasteBoots.NativeGoldCoefficientsQuery.interpret, ``FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.Prepared.query, ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.Compression.pairs, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts.Record, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.Covered] do
    unless counts.getD dependency 0 > 0 do
      throwError "original linear record must retain literal native getters and checked execution"
