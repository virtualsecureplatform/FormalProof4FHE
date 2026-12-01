module
import all FormalProof4FHE.HasteBoots.NativeDeferredBatchCheckedFrames
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsDeferredFramingSmoke

/-- info: 'FormalProof4FHE.HasteBoots.NativeDeferredBatchCheckedFrames.call_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeDeferredBatchCheckedFrames.call_bounds

/-- info: 'FormalProof4FHE.HasteBoots.NativeDeferredBatchCheckedFrames.trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeDeferredBatchCheckedFrames.trace

/-- info: 'FormalProof4FHE.HasteBoots.NativeDeferredBatchCheckedFrames.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeDeferredBatchCheckedFrames.program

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
  requires ``FormalProof4FHE.HasteBoots.NativeDeferredBatchCheckedFrames.call_bounds
    [``FormalProof4FHE.HasteBoots.NativeDeferredBatchVerification.call_spec]
  requires ``FormalProof4FHE.HasteBoots.NativeDeferredBatchCheckedFrames.trace
    [``FormalProof4FHE.HasteBoots.NativeDeferredBatchVerification.call_spec,
     ``FormalProof4FHE.HasteBoots.NativeDeferredBatchVerification.advance_spec,
     ``FormalProof4FHE.HasteBoots.NativeDeferredBatchCheckedFrames.call_bounds,
     ``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.prepared_domain,
     ``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.accepted_extension,
     ``FormalProof4FHE.HasteBoots.NativeDeferredBatchFraming.call_framed]
  requires ``FormalProof4FHE.HasteBoots.NativeDeferredBatchCheckedFrames.program
    [``FormalProof4FHE.HasteBoots.NativeDeferredBatchVerification.program_trace,
     ``FormalProof4FHE.HasteBoots.NativeDeferredBatchCheckedFrames.trace,
     ``FormalProof4FHE.HasteBoots.NativeDeferredBatchFraming.seal_extension]
  for name in [``FormalProof4FHE.HasteBoots.NativeDeferredBatchCheckedFrames.call_bounds,``FormalProof4FHE.HasteBoots.NativeDeferredBatchCheckedFrames.trace,``FormalProof4FHE.HasteBoots.NativeDeferredBatchCheckedFrames.program] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldBatchTranscriptExtension.Domain, `FormalProof4FHE.HasteBoots.NativeDeferredBatchFraming.CallFits, `FormalProof4FHE.HasteBoots.NativeDeferredBatchFraming.PacketDomain, `FormalProof4FHE.HasteBoots.NativeDeferredBatchFraming.Domain, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.Domain, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain] do
            unless counts.getD forbidden 0 = 0 do
              throwError "checked batch framing assumes an independent message domain"
  for name in [``FormalProof4FHE.HasteBoots.NativeDeferredBatchCheckedFrames.call_bounds,``FormalProof4FHE.HasteBoots.NativeDeferredBatchCheckedFrames.trace,``FormalProof4FHE.HasteBoots.NativeDeferredBatchCheckedFrames.program] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.trace_extension, `FormalProof4FHE.HasteBoots.NativeDeferredBatchFraming.trace_framed, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch] do
      unless counts.getD forbidden 0 = 0 do
        throwError "checked batch framing uses independent message domains, probability assumptions or obsolete arithmetic"

noncomputable section
namespace NativeDeferredBatchCheckedFramesCases
open FormalProof4FHE.HasteBoots
open HasteBootsDeferredAvailabilitySmoke (ctx ctxTwo execution executionTwo world)
open OracleProgram (run)
private def selected : NativeDeferredBatchVerification.Outcome Unit → Option (NativeDeferredBatchVerification.Result Unit)
  | .verification result => some result
  | _ => none
private theorem selected_spec (outcome : NativeDeferredBatchVerification.Outcome Unit) (result : NativeDeferredBatchVerification.Result Unit)
    (computed : selected outcome = some result) : outcome = .verification result := by
  cases outcome with
  | sealRejected _ _ => cases computed
  | verification original => cases Option.some.inj computed; rfl
private theorem present (cancel : Bool) : (selected (execution cancel).1).isSome = true := by cases cancel <;> decide +kernel
private def result (cancel : Bool) := (selected (execution cancel).1).get (present cancel)
private theorem computed (cancel : Bool) : (execution cancel).1 = .verification (result cancel) :=
  selected_spec _ _ (Option.some_get (present cancel)).symm
private theorem small : ∀ slot : Fin ctx.registry.val.length, (ctx.registry.val.get slot).parameters.width.val ≤ 4 ∧
    (ctx.registry.val.get slot).parameters.numVariables.val ≤ 21 := by intro slot; fin_cases slot <;> decide +kernel
private theorem counts : ∀ group, (NativeDeferredOpeningBatch.groupClaims ctx.state group).length ≤ 2^21 := by
  intro group; fin_cases group; decide +kernel
example : NativeTranscriptExtension.Extends ctx.state.parent (result false).progress.parent :=
  (NativeDeferredBatchCheckedFrames.program ctx (HasteBootsBatchPcsSmoke.choose false) () world (result false) (computed false) small counts).1
example : NativeDeferredBatchFraming.ValidProgress ctx.tables ctx.fieldFuel (result false).progress :=
  (NativeDeferredBatchCheckedFrames.program ctx (HasteBootsBatchPcsSmoke.choose false) () world (result false) (computed false) small counts).2
    HasteBootsDeferredFramingSmoke.parent_one
example : NativeTranscriptExtension.Extends ctx.state.parent (result true).progress.parent :=
  (NativeDeferredBatchCheckedFrames.program ctx (HasteBootsBatchPcsSmoke.choose true) () world (result true) (computed true) small counts).1
example : (result true).progress.receipts.length = 0 ∧ (result false).progress.receipts.length = 1 := by decide +kernel
private theorem presentTwo : (selected executionTwo.1).isSome = true := by decide +kernel
private def resultTwo := (selected executionTwo.1).get presentTwo
private theorem computedTwo : executionTwo.1 = .verification resultTwo := selected_spec _ _ (Option.some_get presentTwo).symm
private theorem smallTwo : ∀ slot : Fin ctxTwo.registry.val.length, (ctxTwo.registry.val.get slot).parameters.width.val ≤ 4 ∧
    (ctxTwo.registry.val.get slot).parameters.numVariables.val ≤ 21 := by intro slot; fin_cases slot <;> decide +kernel
private theorem countsTwo : ∀ group, (NativeDeferredOpeningBatch.groupClaims ctxTwo.state group).length ≤ 2^21 := by
  intro group; fin_cases group <;> decide +kernel
example : NativeTranscriptExtension.Extends ctxTwo.state.parent resultTwo.progress.parent :=
  (NativeDeferredBatchCheckedFrames.program ctxTwo (HasteBootsBatchPcsSmoke.choose false) () world resultTwo computedTwo smallTwo countsTwo).1
example : NativeDeferredBatchFraming.ValidProgress ctxTwo.tables ctxTwo.fieldFuel resultTwo.progress :=
  (NativeDeferredBatchCheckedFrames.program ctxTwo (HasteBootsBatchPcsSmoke.choose false) () world resultTwo computedTwo smallTwo countsTwo).2
    HasteBootsDeferredFramingSmoke.parent_two
example : resultTwo.progress.receipts.map (fun receipt => receipt.call.slot) = [0] := by decide +kernel
end NativeDeferredBatchCheckedFramesCases

end
