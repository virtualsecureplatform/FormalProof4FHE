module
import all FormalProof4FHE.HasteBoots.QuotedReceiptFirstRead
import Lean

import all FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage
import all Init.Data.String.Defs

/-- info: 'FormalProof4FHE.HasteBoots.QuotedReceiptFirstRead.input_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.QuotedReceiptFirstRead.input_apart

/-- info: 'FormalProof4FHE.HasteBoots.QuotedReceiptFirstRead.named_or_event' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.QuotedReceiptFirstRead.named_or_event

/-- info: 'FormalProof4FHE.HasteBoots.QuotedReceiptFirstRead.named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.QuotedReceiptFirstRead.named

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
  requires ``FormalProof4FHE.HasteBoots.QuotedReceiptFirstRead.input_apart
    [``FormalProof4FHE.HasteBoots.NativeTranscript.receipt_decode_rejected]
  requires ``FormalProof4FHE.HasteBoots.QuotedReceiptFirstRead.named_or_event
    [``FormalProof4FHE.HasteBoots.ReceiptPayloadView.seen, ``FormalProof4FHE.HasteBoots.ProgramFirstStreamRead.of_output, ``FormalProof4FHE.HasteBoots.ReceiptFirstReadCoverage.before_of_unseen, ``FormalProof4FHE.HasteBoots.ReceiptFirstReadCoverage.output_before, ``FormalProof4FHE.HasteBoots.ReceiptDigestTargets.observed]
  requires ``FormalProof4FHE.HasteBoots.QuotedReceiptFirstRead.named
    [``FormalProof4FHE.HasteBoots.QuotedReceiptFirstRead.named_or_event]

namespace LinearReceiptLineageCases
open FormalProof4FHE.HasteBoots
noncomputable section
private def world : InputIndexedOracle.World := fun _ => 0
private def parent : NativeTranscript.Transcript := ⟨[],fun _ => 0⟩
private def start : NativeGoldNttRelationSampling.Compression := ⟨parent,[]⟩
private def collect := NativeGoldLinearSampling.compress 1 1 2 start
private def after : NativeGoldNttRelationSampling.Compression :=
  match (OracleProgram.run collect world).run.1 with | .done progress => progress | _ => start
private def firstPhase : NativeFieldVector.State :=
  ((NativeFieldVector.execute NativeFields.goldilocksModulus 1
    (NativeFieldVector.initial (NativePrimeRequest.phase NativeFields.goldilocksModulus parent .vector
      NativeGoldLinearPhaseFrames.label 1) 1) world).1)
private def future : InputIndexedOracle.Input :=
  (after.entries[1]?.map (fun entry => (NativeGoldLinearPhaseTrace.pending entry).input)).getD []
private theorem quoted : ReceiptFrameView.frame world firstPhase.phase ∈ ReceiptFrameView.frames future := by decide +kernel
example : firstPhase.phase.consumed = List.replicate 8 0 ∧ firstPhase.values = [0] := by decide +kernel
example : (ReceiptFrameView.frame world firstPhase.phase).message.length = 80 := by decide +kernel
-- Rejection and zero fuel retain a suspended collector, without a completion receipt.
example : (match (OracleProgram.run (NativeGoldLinearSampling.compress 1 0 2 start) world).run.1 with
    | .suspended _ _ state _ => (state.phase.consumed.length,state.remaining) | _ => (99,99)) = (0,1) := by decide +kernel
example : (match (OracleProgram.run (NativeGoldLinearSampling.compress 1 2 2 start) (fun _ => 255)).run.1 with
    | .suspended _ _ state _ => (state.phase.consumed.length,state.remaining) | _ => (99,99)) = (16,1) := by decide +kernel
-- The future phase input is queried before either native phase starts.
private def program : OracleProgram.Program NativeGoldNttRelationSampling.Result := .read future 99 1 (fun _ => collect)
private def outer : ProgramFirstStreamRead.First program world future :=
  ⟨0,99,1,fun _ => collect,rfl,rfl,rfl,by decide,rfl⟩
private theorem receipt : NativeTranscript.Observation.output (NativeReceiptPrefixView.key firstPhase.phase.consumed) 0
    (InputIndexedOracle.bytes world (NativeReceiptPrefixView.key firstPhase.phase.consumed) 0 64) ∈
      (OracleProgram.run program world).run.2 := by decide +kernel
example : (OracleProgram.run program world).run.2[0]? = some (.output future 99 [0]) ∧
    (OracleProgram.run program world).run.2[4]? = some (.output (NativeReceiptPrefixView.key firstPhase.phase.consumed) 0 (List.replicate 64 0)) := by decide +kernel
-- An orphan future-phase prequery is charged by the existing receipt event.
example : ProgramReceiptCoverage.Bad program world := by
  rcases QuotedReceiptFirstRead.named_or_event program world future firstPhase.phase outer quoted receipt with named | ⟨first,_,hit⟩
  · change _ ∈ ReceiptPayloadView.payloads [] at named
    simp only [ReceiptPayloadView.payloads,List.filterMap_nil,List.toFinset_nil,Finset.notMem_empty] at named
  · exact ⟨first.position,hit⟩
-- A far-offset receipt prequery still names its full raw consumed payload.
private def early : OracleProgram.Program NativeGoldNttRelationSampling.Result :=
  .read (NativeReceiptPrefixView.key firstPhase.phase.consumed) 999 1 (fun _ => .read future 99 1 (fun _ => collect))
example : (OracleProgram.runPrefix 1 early world).run.2 =
    [.output (NativeReceiptPrefixView.key firstPhase.phase.consumed) 999 [0]] := by decide +kernel
example : firstPhase.phase.consumed ∈ ReceiptPayloadView.payloads (OracleProgram.runPrefix 1 early world).run.2 := by
  apply ReceiptPayloadView.observed _ [0] 999 _ (by decide)
  change _ ∈ [NativeTranscript.Observation.output (NativeReceiptPrefixView.key firstPhase.phase.consumed) 999 [0]]
  exact List.mem_cons_self
end
end LinearReceiptLineageCases
