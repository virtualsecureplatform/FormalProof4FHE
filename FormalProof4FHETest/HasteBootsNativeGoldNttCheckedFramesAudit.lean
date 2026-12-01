module
import all FormalProof4FHE.HasteBoots.NativeGoldNttCheckedFrames
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsDeferredAvailabilitySmoke

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttCheckedFrames.query_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttCheckedFrames.query_count

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttCheckedFrames.trace_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttCheckedFrames.trace_extension

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttCheckedFrames.program_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttCheckedFrames.program_extension

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttCheckedFrames.receipt_domain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttCheckedFrames.receipt_domain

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttCheckedFrames.query_count
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.rowPoints_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.prepare_spec]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttCheckedFrames.trace_extension
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.advance_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.accepted_extension]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttCheckedFrames.program_extension
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.loop_trace,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttCheckedFrames.query_count,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttCheckedFrames.trace_extension]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttCheckedFrames.receipt_domain
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttCheckedFrames.query_count,
     ``FormalProof4FHE.HasteBoots.NativeGoldBatchPcsProgram.completed_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.prepared_domain,
     ``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.accepted_extension]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldNttCheckedFrames.query_count,``FormalProof4FHE.HasteBoots.NativeGoldNttCheckedFrames.trace_extension,``FormalProof4FHE.HasteBoots.NativeGoldNttCheckedFrames.program_extension,``FormalProof4FHE.HasteBoots.NativeGoldNttCheckedFrames.receipt_domain] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldBatchTranscriptExtension.Domain, `FormalProof4FHE.HasteBoots.NativeDeferredBatchFraming.CallFits, `FormalProof4FHE.HasteBoots.NativeDeferredBatchFraming.PacketDomain, `FormalProof4FHE.HasteBoots.NativeDeferredBatchFraming.Domain, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.Domain, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain] do
            unless counts.getD forbidden 0 = 0 do
              throwError "checked batch framing assumes an independent message domain"
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldNttCheckedFrames.query_count,``FormalProof4FHE.HasteBoots.NativeGoldNttCheckedFrames.trace_extension,``FormalProof4FHE.HasteBoots.NativeGoldNttCheckedFrames.program_extension,``FormalProof4FHE.HasteBoots.NativeGoldNttCheckedFrames.receipt_domain] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.trace_extension, `FormalProof4FHE.HasteBoots.NativeDeferredBatchFraming.trace_framed, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch] do
      unless counts.getD forbidden 0 = 0 do
        throwError "checked batch framing uses independent message domains, probability assumptions or obsolete arithmetic"

noncomputable section
namespace NativeGoldNttCheckedFramesCases
open FormalProof4FHE.HasteBoots
open HasteBootsDeferredAvailabilitySmoke (native)
open NativeGoldNttRelationOpenings (Progress Result)
open OracleProgram (run)
private def items : List NativeGoldNttRelationOpenings.Item := [((⟨native.parameters,native.root⟩,native.values),native.opening)]
private def before : Progress Unit := ⟨native.parent,(),[]⟩
private def result := (run (NativeGoldNttRelationOpenings.loop native.tables native.queries native.fieldFuel
  (HasteBootsBatchPcsSmoke.choose false) 6 0 items before) HasteBootsBatchPcsSmoke.Accepted.world).run.1
private def selected : Result Unit → Option (Progress Unit)
  | .done progress => some progress
  | _ => none
private theorem present : (selected result).isSome = true := by decide +kernel
private def progress := (selected result).get present
private theorem selected_spec (outcome : Result Unit) (progress : Progress Unit)
    (computed : selected outcome = some progress) : outcome = .done progress := by
  cases outcome with
  | stopped _ _ _ => cases computed
  | done original => cases Option.some.inj computed; rfl
private theorem computed : result = .done progress := selected_spec _ _ (Option.some_get present).symm
example : progress.receipts.length = 1 ∧ (progress.receipts.map (fun receipt => receipt.call.query.val.length)) = [4] := by decide +kernel
example : NativeTranscriptExtension.Extends before.parent progress.parent := by
  have trace := NativeGoldNttRelationOpenings.loop_trace native.tables native.queries native.fieldFuel
    (HasteBootsBatchPcsSmoke.choose false) 6 0 items before HasteBootsBatchPcsSmoke.Accepted.world
  apply NativeGoldNttCheckedFrames.trace_extension trace (by decide +kernel) ?_ progress computed
  intro item member
  simp only [items,List.mem_singleton] at member
  rw [member]
  decide +kernel
example : progress.receipts.map (fun receipt => receipt.call.source.root) = [native.root] := by decide +kernel
end NativeGoldNttCheckedFramesCases

end
