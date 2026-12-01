module
import all FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsBatchPcsSmoke

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.group_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.group_count

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.prepared_checks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.prepared_checks

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.metadata_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.metadata_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.response_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.response_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.prepared_domain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.prepared_domain

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.prepared_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.prepared_extension

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.accepted_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.accepted_extension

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.group_count
    [``FormalProof4FHE.HasteBoots.BatchGrouping.step,
     ``FormalProof4FHE.HasteBoots.BatchGrouping.run]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.prepared_checks
    [``FormalProof4FHE.HasteBoots.NativeGoldBatchPcsProgram.prepared_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldBatchColumns.columns_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldBatchPrelude.sampling_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldBatchBinding.bound_origin]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.metadata_length
    [``FormalProof4FHE.HasteBoots.NativeGoldBatchBinding.check_iff,
     ``FormalProof4FHE.HasteBoots.CheckedBatchMetadataSize.bodies_length,
     ``FormalProof4FHE.HasteBoots.NativeUsizeMessage.encode_length]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.response_length
    [``FormalProof4FHE.HasteBoots.NativeBrakedownParameters.computed_sizes,
     ``FormalProof4FHE.HasteBoots.NativeGoldBatchOpening.check_iff,
     ``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.group_count,
     ``FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize.row_length,
     ``FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize.flatMap_length_le]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.prepared_domain
    [``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.prepared_checks,
     ``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.metadata_length,
     ``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.response_length]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.prepared_extension
    [``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.prepared_domain,
     ``FormalProof4FHE.HasteBoots.NativeGoldBatchTranscriptExtension.prepared]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.accepted_extension
    [``FormalProof4FHE.HasteBoots.NativeGoldBatchPcsProgram.completed_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.prepared_domain,
     ``FormalProof4FHE.HasteBoots.NativeGoldBatchTranscriptExtension.accepted]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.group_count,``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.prepared_checks,``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.metadata_length,``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.response_length,``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.prepared_domain,``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.prepared_extension,``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.accepted_extension] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldBatchTranscriptExtension.Domain, `FormalProof4FHE.HasteBoots.NativeDeferredBatchFraming.CallFits, `FormalProof4FHE.HasteBoots.NativeDeferredBatchFraming.PacketDomain, `FormalProof4FHE.HasteBoots.NativeDeferredBatchFraming.Domain, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.Domain, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain] do
            unless counts.getD forbidden 0 = 0 do
              throwError "checked batch framing assumes an independent message domain"
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.group_count,``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.prepared_checks,``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.metadata_length,``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.response_length,``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.prepared_domain,``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.prepared_extension,``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.accepted_extension] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.trace_extension, `FormalProof4FHE.HasteBoots.NativeDeferredBatchFraming.trace_framed, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch] do
      unless counts.getD forbidden 0 = 0 do
        throwError "checked batch framing uses independent message domains, probability assumptions or obsolete arithmetic"

noncomputable section
namespace NativeGoldBatchCheckedFramesCases
open FormalProof4FHE.HasteBoots
private def ctx := HasteBootsBatchPcsSmoke.Accepted.context.get (by decide +kernel)
private def result := (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) HasteBootsBatchPcsSmoke.Accepted.world).run.1
private def selected : NativeGoldBatchPcsProgram.PrefixOutcome → Option NativeGoldBatchPcsProgram.Prepared
  | .prepared work => some work
  | _ => none
private theorem present : (selected result).isSome = true := by decide +kernel
private def work := (selected result).get present
private theorem selected_spec (outcome : NativeGoldBatchPcsProgram.PrefixOutcome) (work : NativeGoldBatchPcsProgram.Prepared)
    (computed : selected outcome = some work) : outcome = .prepared work := by
  cases outcome with
  | prior _ => cases computed
  | encodingUnavailable => cases computed
  | pairingUnavailable => cases computed
  | prepared original => cases Option.some.inj computed; rfl
private theorem computed : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) HasteBootsBatchPcsSmoke.Accepted.world).run.1 = .prepared work :=
  selected_spec result work (Option.some_get present).symm
example : ctx.queries.val.length = 4 ∧ NativeGoldQueryGroups.groupCount ctx.parameters.leftVariables.val ctx.queries = 2 := by decide +kernel
example : NativeGoldBatchTranscriptExtension.Domain ctx :=
  NativeGoldBatchCheckedFrames.prepared_domain ctx HasteBootsBatchPcsSmoke.Accepted.world work computed (by decide +kernel) (by decide +kernel) (by decide +kernel)
example : NativeTranscriptExtension.Extends ctx.parent work.sample.transcript :=
  NativeGoldBatchCheckedFrames.prepared_extension ctx HasteBootsBatchPcsSmoke.Accepted.world work computed (by decide +kernel) (by decide +kernel) (by decide +kernel)
example : ctx.opening.test.val.length = work.geometry.responseWords ∧
    ctx.opening.evaluations.val.map (fun row => row.val.length) = [work.geometry.responseWords,work.geometry.responseWords] := by decide +kernel
example : NativeGoldQueryGroups.groupCount 0 ctx.queries ≤ ctx.queries.val.length :=
  NativeGoldBatchCheckedFrames.group_count 0 ctx.queries
end NativeGoldBatchCheckedFramesCases

end
