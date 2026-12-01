module
import all FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix
import all FormalProof4FHETest.HasteBootsSmoke
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.machine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.machine

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.Reader' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.Reader

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.Rounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.Rounds

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.protocol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.protocol

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.chain

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.round_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.round_count

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.completed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.completed

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.radix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.radix

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.output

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
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.output
    [``FormalProof4FHE.HasteBoots.NativeSharedLookupExecution.bound_origin, ``FormalProof4FHE.HasteBoots.LookupScalarTrace.origin_unique, ``FormalProof4FHE.HasteBoots.NativeScalarBatchContract.finished_contract]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.machine
    [``FormalProof4FHE.HasteBoots.NativeScalarBatchVerifier.execute, ``FormalProof4FHE.HasteBoots.NativeScalarBatchVerifier.initial]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.Rounds
    [``FormalProof4FHE.HasteBoots.NativeSharedLookupExecution.protocol, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.Reader]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.protocol
    [``FormalProof4FHE.HasteBoots.NativeSharedLookupExecution.bound_origin, ``FormalProof4FHE.HasteBoots.NativeSharedLookupBody.body_bound, ``FormalProof4FHE.HasteBoots.LookupScalarTrace.origin_unique, ``FormalProof4FHE.HasteBoots.NativeScalarBatchHistory.initialized_linked, ``FormalProof4FHE.HasteBoots.ScalarCompletedPrefix.ordinal, ``FormalProof4FHE.HasteBoots.ScalarCompletedOrigin.initialized, ``FormalProof4FHE.HasteBoots.ScalarCompletedPrefix.producing_before, ``FormalProof4FHE.HasteBoots.ScalarCompletedPrefix.producing_point, ``FormalProof4FHE.HasteBoots.NativeScalarBatchRoundMeaning.initialized_rounds, ``FormalProof4FHE.HasteBoots.NativeScalarBatchVerifierInvariant.execute_valid]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.chain
    [``FormalProof4FHE.HasteBoots.NativeSharedLookupExecution.bound_origin, ``FormalProof4FHE.HasteBoots.NativeScalarBatchHistory.initialized_linked]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.round_count
    [``FormalProof4FHE.HasteBoots.NativeScalarBatchContract.finished_contract, ``FormalProof4FHE.HasteBoots.NativeScalarBatchContract.contract_output, ``FormalProof4FHE.HasteBoots.LookupIdentityView.View.claimPoint]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.completed
    [``FormalProof4FHE.HasteBoots.OpeningReceiptProofSource.helper_execution, ``FormalProof4FHE.HasteBoots.LookupHelperClaimMeaning.native_body, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.protocol]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.radix
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.program_origin, ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.completion_spec, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.completed]
  let reader := constants (← getConstInfo ``FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.Reader.mk).type
  for required in [``FormalProof4FHE.HasteBoots.NativeScalarBatchRoundMeaning.RoundMeaning,
      ``FormalProof4FHE.HasteBoots.NativeScalarBatchRoundPacket.packet,
      ``FormalProof4FHE.HasteBoots.ScalarCompletedOrigin.Produced,
      ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.prior,
      ``FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.machine,
      ``FormalProof4FHE.HasteBoots.NativeScalarBatchVerifier.State.expected,
      ``FormalProof4FHE.HasteBoots.NativeScalarBatchVerifier.State.point] do
    unless reader.getD required 0 > 0 do
      throwError "the native reader must retain {required}"

namespace FormalProof4FHE.HasteBoots.OriginalLookupRoundCases
open HasteBootsSmoke.ScalarHistorySmoke
open NativeScalarBatchVerifier
noncomputable section

-- Native packet ordinals distinguish occurrences even with identical zero challenges.
example : (finalMachine.completed.take 0).map (fun entry => entry.challenge) = [] ∧
    (finalMachine.completed.take 1).map (fun entry => entry.challenge) = [NativeGoldLookup.zero] := by decide +kernel

-- Recover the actual second producing sampler, including its exact retained prefix.
example : ∃ tick < 9, ScalarCompletedOrigin.Produced
    (execute statement proof tick (initial parent statement proof) zeroWorld).1 zeroWorld
      (finalMachine.completed[1]'(by decide +kernel)) ∧
    (execute statement proof tick (initial parent statement proof) zeroWorld).1.completed =
      finalMachine.completed.take 1 ∧
    (execute statement proof tick (initial parent statement proof) zeroWorld).1.state.point = [NativeGoldLookup.zero] := by
  let entry := finalMachine.completed[1]'(by decide +kernel)
  have member : entry ∈ finalMachine.completed := List.getElem_mem _
  obtain ⟨tick,bounded,produced⟩ := ScalarCompletedOrigin.initialized parent statement proof 9 zeroWorld entry member
  have parts : finalMachine.completed = finalMachine.completed.take 1 ++ entry :: [] := by rfl
  have earlier := ScalarCompletedPrefix.producing_before parent (NativeScalarBatchWire.bindStatement parent statement)
    statement proof accepted 9 tick (Nat.le_of_lt bounded) zeroWorld entry produced (finalMachine.completed.take 1) [] parts
  have point := ScalarCompletedPrefix.producing_point parent (NativeScalarBatchWire.bindStatement parent statement)
    statement proof accepted 9 tick (Nat.le_of_lt bounded) zeroWorld entry produced (finalMachine.completed.take 1) [] parts
  refine ⟨tick,bounded,produced,earlier,?_⟩
  exact point.trans (by decide +kernel)

-- A native reader cannot be asserted for a packet missing from the original proof.
example (ctx : NativeGoldHelperVerification.Context (NativePrefixCodec.Vector NativeGoldBatchOpening.Opening))
    (world : InputIndexedOracle.World) (body : NativeSharedLookupBody.Bound)
    (origin : AllocatedLookupIdentity.NativeOrigin ctx world body) (entry : CompletedRound)
    (missing : NativeScalarBatchRoundPacket.packet entry.packet.round ctx.proof.algebra = none) :
    ¬ OriginalGoldLookupRoundPrefix.Reader ctx world body origin entry := by
  intro reader
  have packet := reader.packet
  rw [missing] at packet
  contradiction

end
end FormalProof4FHE.HasteBoots.OriginalLookupRoundCases
