module
import all FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage.ordered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage.ordered

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage.fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage.fields

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage.finished' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage.finished

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage.traced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage.traced

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage.receipt_output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage.receipt_output

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage.pending_extension' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage.pending_extension

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage.quoted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage.quoted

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage.ordered
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.step_spec, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.entries_prefix, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.readers]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage.fields
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.collector, ``FormalProof4FHE.HasteBoots.NativeTranscriptExtension.execute_fields]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage.finished
    [``FormalProof4FHE.HasteBoots.NativeFieldReceipt.finished_origin]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage.traced
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.collector, ``FormalProof4FHE.HasteBoots.FieldConsumedReplay.execute, ``FormalProof4FHE.HasteBoots.FieldConsumedReplay.initial]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage.receipt_output
    [``FormalProof4FHE.HasteBoots.NativeFieldReceipt.finished_origin, ``FormalProof4FHE.HasteBoots.NativeTranscript.receipt_observations]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage.pending_extension
    [``FormalProof4FHE.HasteBoots.NativePrimeIndexExtension.prime_prepare, ``FormalProof4FHE.HasteBoots.NativeTranscriptExtension.beginField]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage.quoted
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage.ordered, ``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage.fields, ``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage.finished, ``FormalProof4FHE.HasteBoots.ReceiptFrameView.member]
