module
import all FormalProof4FHE.HasteBoots.NativeDeferredBatchReceiptDomains
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsClaimReceiptCoverageSmoke

/-- info: 'FormalProof4FHE.HasteBoots.NativeDeferredBatchReceiptDomains.Domains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeDeferredBatchReceiptDomains.Domains

/-- info: 'FormalProof4FHE.HasteBoots.NativeDeferredBatchReceiptDomains.trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeDeferredBatchReceiptDomains.trace

/-- info: 'FormalProof4FHE.HasteBoots.NativeDeferredBatchReceiptDomains.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeDeferredBatchReceiptDomains.program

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
  requires ``FormalProof4FHE.HasteBoots.NativeDeferredBatchReceiptDomains.Domains
    [``FormalProof4FHE.HasteBoots.NativeDeferredBatchFraming.CallFits]
  requires ``FormalProof4FHE.HasteBoots.NativeDeferredBatchReceiptDomains.trace
    [``FormalProof4FHE.HasteBoots.NativeDeferredBatchVerification.call_spec, ``FormalProof4FHE.HasteBoots.NativeDeferredBatchCheckedFrames.call_bounds, ``FormalProof4FHE.HasteBoots.NativeDeferredBatchVerification.advance_spec, ``FormalProof4FHE.HasteBoots.NativeGoldBatchPcsProgram.completed_origin, ``FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames.prepared_domain]
  requires ``FormalProof4FHE.HasteBoots.NativeDeferredBatchReceiptDomains.program
    [``FormalProof4FHE.HasteBoots.NativeDeferredBatchVerification.program_trace, ``FormalProof4FHE.HasteBoots.NativeDeferredBatchReceiptDomains.trace]

noncomputable section
namespace ReceiptDomainCases
open FormalProof4FHE.HasteBoots
open HasteBootsDeferredAvailabilitySmoke (ctx world executionTwo ctxTwo)
open ClaimReceiptCoverageSmoke (after receipt executed)
private theorem small : ∀ slot : Fin ctx.registry.val.length,
    (ctx.registry.val.get slot).parameters.width.val ≤ 4 ∧ (ctx.registry.val.get slot).parameters.numVariables.val ≤ 21 := by
  intro slot
  fin_cases slot <;> decide +kernel
private theorem counts : ∀ group, (NativeDeferredOpeningBatch.groupClaims ctx.state group).length ≤ 2^21 := by
  intro group
  fin_cases group; decide +kernel
example : NativeDeferredBatchReceiptDomains.Domains after :=
  NativeDeferredBatchReceiptDomains.program ctx (HasteBootsBatchPcsSmoke.choose false) () world (.done after) executed small counts
/-- This actual group has four queries, so the result does not rely on a singleton premise. -/
example : (receipt.call.queries.val.length,after.receipts.length) = (4,1) := by decide +kernel
private def resultOf : NativeDeferredBatchVerification.Outcome Unit → Option (NativeDeferredBatchVerification.Result Unit)
  | .verification result => some result
  | _ => none
private def stopped := (resultOf executionTwo.1).get (by decide +kernel)
private theorem stoppedAt :
    (OracleProgram.run (NativeDeferredBatchVerification.program ctxTwo (HasteBootsBatchPcsSmoke.choose false) ()) world).run.1 =
      .verification stopped := by
  have present : (resultOf executionTwo.1).isSome = true := by decide +kernel
  change executionTwo.1 = _
  cases equal : executionTwo.1 with
  | sealRejected state reason => simp only [equal,resultOf,Option.isSome_none,Bool.false_eq_true] at present
  | verification result => simp only [stopped,equal,resultOf,Option.get_some]
private theorem smallTwo : ∀ slot : Fin ctxTwo.registry.val.length,
    (ctxTwo.registry.val.get slot).parameters.width.val ≤ 4 ∧ (ctxTwo.registry.val.get slot).parameters.numVariables.val ≤ 21 := by
  intro slot
  fin_cases slot <;> decide +kernel
private theorem countsTwo : ∀ group, (NativeDeferredOpeningBatch.groupClaims ctxTwo.state group).length ≤ 2^21 := by
  intro group
  fin_cases group <;> decide +kernel
example : NativeDeferredBatchReceiptDomains.Domains stopped.progress :=
  NativeDeferredBatchReceiptDomains.program ctxTwo (HasteBootsBatchPcsSmoke.choose false) () world stopped stoppedAt smallTwo countsTwo
/-- A rejected later root retains only the earlier accepted owner's domain. -/
example : (stopped.progress.receipts.map (fun entry => entry.call.slot),
    HasteBootsDeferredAvailabilitySmoke.resultTag executionTwo.1) = ([0],2) := by decide +kernel
end ReceiptDomainCases

end
