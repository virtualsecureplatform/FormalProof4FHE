module
import all FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence
import Lean

import all FormalProof4FHE.HasteBoots.ReceiptCandidateCompletion
import all Init.Data.String.Defs

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence.Entry' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence.Entry

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence.frame' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence.frame

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence.frame_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence.frame_eq

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence.pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence.pending

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence.finished' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence.finished

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence.trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence.trace

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence.Ordered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence.Ordered

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence.reader' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence.reader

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence.frame
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseFrames.receiptFrame]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence.frame_eq
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage.fields]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence.pending
    [``FormalProof4FHE.HasteBoots.ReceiptSequence.append, ``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseFrames.pending_input, ``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseFrames.request_valid]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence.finished
    [``FormalProof4FHE.HasteBoots.ReceiptSequence.append, ``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseFrames.finished, ``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseFrames.receipt_valid]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence.trace
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.step_spec, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence.finished, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence.pending]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence.Ordered
    [``FormalProof4FHE.HasteBoots.ReceiptFrameView.frames, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence.frame]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence.reader
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence.trace]

namespace LinearReceiptSequenceCases
open FormalProof4FHE.HasteBoots
noncomputable section
private def world : InputIndexedOracle.World := fun _ => 0
private def oldPhase : NativeTranscript.FieldPhase := ⟨⟨[],fun _ => 0⟩,NativeGoldLinearPhaseFrames.label,List.replicate 8 0⟩
private def old := ReceiptFrameView.frame world oldPhase
private def parent : NativeTranscript.Transcript := ⟨TranscriptFrame.encodeMany [old,old],fun _ => 0⟩
private def start : NativeGoldNttRelationSampling.Compression := ⟨parent,[]⟩
private def collect := NativeGoldLinearSampling.compress 1 1 3 start
private def after : NativeGoldNttRelationSampling.Compression :=
  match (OracleProgram.run collect world).run.1 with | .done progress => progress | _ => start
private def pendingInputs := after.entries.map (fun entry => (NativeGoldLinearPhaseTrace.pending entry).input)
-- Two identical arbitrary parent receipts remain before all original phases.
example : pendingInputs.map (fun input => (ReceiptFrameView.frames input).length) = [2,3,4] := by decide +kernel
-- All actual native receipts are also identical here; original positions retain multiplicity.
example : pendingInputs.map ReceiptFrameView.frames = [[old,old],[old,old,old],[old,old,old,old]] := by decide +kernel
example : ReceiptFrameView.frames after.parent.input = [old,old,old,old,old] := by decide +kernel
example : (after.entries.map (NativeGoldLinearReceiptSequence.frame world)) = [old,old,old] := by decide +kernel
-- Initial entry storage does not advance the current native phase ordinal.
private def prefilled : NativeGoldNttRelationSampling.Compression := ⟨parent,after.entries.take 1⟩
private def more : NativeGoldNttRelationSampling.Compression :=
  match (OracleProgram.run (NativeGoldLinearSampling.compress 1 1 3 prefilled) world).run.1 with
  | .done progress => progress | _ => prefilled
example : more.entries.length = 4 ∧ (more.entries.drop 1).map (fun entry =>
    (ReceiptFrameView.frames (NativeGoldLinearPhaseTrace.pending entry).input).length) = [2,3,4] := by decide +kernel
-- Rejected chunks have no receipt until the phase completes.
example : (match (OracleProgram.run (NativeGoldLinearSampling.compress 1 2 3 start) (fun _ => 255)).run.1 with
    | .suspended _ _ state _ => (state.phase.consumed.length,(ReceiptFrameView.frames state.phase.pending.input).length)
    | _ => (99,99)) = (16,2) := by decide +kernel
private def current := pendingInputs[2]?.getD []
private def other : InputIndexedOracle.World := fun coordinate => if coordinate = .inl (current,0) then 1 else 0
private def otherAfter : NativeGoldNttRelationSampling.Compression :=
  match (OracleProgram.run collect other).run.1 with | .done progress => progress | _ => start
-- A changed current field byte preserves all earlier literal inputs and raw coefficients.
example : otherAfter.entries.map (fun entry => entry.1.state.values) = [[0],[0],[1]] := by decide +kernel
example : otherAfter.entries.map (fun entry => (NativeGoldLinearPhaseTrace.pending entry).input) = pendingInputs := by decide +kernel
-- Consumed receipts retain the changed raw byte even though this world returns colliding digests.
example : otherAfter.entries.map (fun entry => entry.1.state.phase.consumed) =
    [List.replicate 8 0,List.replicate 8 0,1::List.replicate 7 0] := by decide +kernel
-- Analysis-only completion of receipt keys does not touch the framed current field stream.
example : CausalStreamExposure.seen (ReceiptCandidateCompletion.observations [List.replicate 8 0] world) current = false := by decide +kernel
end
end LinearReceiptSequenceCases
