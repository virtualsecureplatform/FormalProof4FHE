module
import all FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldLinearSamplingAudit

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.received' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.received

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.tables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.tables

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.Checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.Checked

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.checked

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.Covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.Covered

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.truth_or_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.truth_or_covered

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.passes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.passes

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.Miss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.Miss

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.relation_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.relation_failure

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.miss_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.miss_witness

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.tables_heq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.tables_heq

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.relation_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.relation_iff

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.relation_failure_body' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.relation_failure_body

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
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.received
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearFieldCheck.value, ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.Context.proof, ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.Proof.linear]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.tables
    [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.logical, ``FormalProof4FHE.HasteBoots.GoldContextInput.bytes, ``FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.linearSource]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.Checked
    [``FormalProof4FHE.HasteBoots.PackedLinear.check, ``FormalProof4FHE.HasteBoots.DecompositionLinear.relations, ``FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.received]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.checked
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.program_origin, ``FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.initialized, ``FormalProof4FHE.HasteBoots.NativeGoldLinearWire.binding_origin, ``FormalProof4FHE.HasteBoots.NativeGoldLinearFieldCheck.checked, ``FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.facts, ``FormalProof4FHE.HasteBoots.NativeGoldLinearFieldCheck.evaluate_indices]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.Covered
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts.Record, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.Covered]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.truth_or_covered
    [``FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.Common.rows, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts.Record.source, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts.Record.value, ``FormalProof4FHE.HasteBoots.NativeGoldLinearFieldCheck.value_row]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.passes
    [``FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.truth_or_covered]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.Miss
    [``FormalProof4FHE.HasteBoots.DecompositionLinear.Relation, ``FormalProof4FHE.HasteBoots.DecompositionLinear.relations, ``FormalProof4FHE.HasteBoots.PackedLinear.residual, ``FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.tables, ``FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.Common.query]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.relation_failure
    [``FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.passes, ``FormalProof4FHE.HasteBoots.PackedLinear.fold_residual, ``FormalProof4FHE.HasteBoots.PackedLinear.check_iff]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.miss_witness
    [``FormalProof4FHE.HasteBoots.DecompositionLinear.holds_iff, ``FormalProof4FHE.HasteBoots.PackedLinear.Holds]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.tables_heq
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.source_rows, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.source_width, ``FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.linearSource]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.relation_iff
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.source_rows, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.source_width, ``FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.tables_heq]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.relation_failure_body
    [``FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.relation_failure, ``FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.relation_iff]
  let value ← body ``FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression.Miss
  liftTermElabM do
    lambdaTelescope value fun _ result => do
      unless result.isAppOfArity ``And 2 do
        throwError "compression miss must retain falsity and all-relation agreement"
      match result.appArg!.consumeMData with
      | .forallE .. => pure ()
      | _ => throwError "compression miss must retain every trusted relation passing the same query"

namespace OriginalLinearCompressionCases
open FormalProof4FHE.HasteBoots
noncomputable section
private def sampled : NativeGoldNttRelationSampling.Compression :=
  match (OracleProgram.run (NativeGoldLinearSampling.compress 4 4 1 NativeGoldLinearSamplingCases.before) NativeGoldPbsEntryCases.world).run.1 with
  | .done after => after
  | _ => NativeGoldLinearSamplingCases.before
private def read := NativeGoldCoefficientsQuery.interpret 4 1 ⟨sampled.pairs,none⟩
private def hidden (cell : MatrixFold.Cube 1) (_ : Fin 4) : NativeFields.Goldilocks := if cell.1 then 1 else 0

-- A real native query can miss a nonzero residual. This is the arithmetic
-- compression event, not a claim that the underlying relation became true.
example : (sampled.entries.length,read.map (fun query => List.ofFn (fun lane => (query.query.fold hidden lane).val))) =
    (1,some [0,0,0,0]) ∧ (hidden (true,()) 0).val = 1 := by decide +kernel

-- Missing one false relation is insufficient: every native relation must
-- pass the same received rows, as retained in the compression event.
private def values : NativeGoldLinearWire.Proof :=
  ⟨⟨[⟨[0,0,0,0],by decide⟩,⟨[1,1,1,1],by decide⟩],by decide⟩,⟨[],by decide⟩⟩
private def first : NativeGoldLinearWire.Relation := ⟨[(1,0)],by decide⟩
private def second : NativeGoldLinearWire.Relation := ⟨[(1,1)],by decide⟩
example : NativeGoldLinearWire.check 4 ⟨[first],by decide⟩ values = true ∧
    NativeGoldLinearWire.check 4 ⟨[first,second],by decide⟩ values = false := by decide +kernel
end
end OriginalLinearCompressionCases
