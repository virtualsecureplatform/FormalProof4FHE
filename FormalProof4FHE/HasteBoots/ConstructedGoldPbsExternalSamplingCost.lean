module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRootWork
public import FormalProof4FHE.HasteBoots.NativeFieldObservationScope
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSamplingCost
open InputIndexedOracle (Input World)
open NativeTranscript (Transcript FieldPhase Observation)
open NativeFieldVector (State advance execute)
open ConstructedGoldPbsExternalVerifier (observationWork)
open ClosedByteMachineRootBudget (inputWork)
open OracleProgram (run)
noncomputable section

private theorem consumed_step (p : ℕ) (s : State) (w : World) :
    (advance p s (CanonicalTranscriptSampler.executePrefix p 1 s.phase w).1).phase.consumed.length =
      s.phase.consumed.length + CanonicalByteSampler.byteCount p := by
  simp only [CanonicalTranscriptSampler.executePrefix,NativeTranscript.drawField,WriterT.run_mk]
  by_cases accepted : CanonicalTranscriptSampler.candidate p (InputIndexedOracle.bytes w s.phase.pending.input
      s.phase.consumed.length (CanonicalByteSampler.byteCount p)) < p <;> simp [accepted,CanonicalTranscriptSampler.completed,CanonicalTranscriptSampler.prepend,
    CanonicalTranscriptSampler.paused,advance,InputIndexedOracle.bytes_length]

/-- Each attempted draw reads the same pending transcript, including a rejected
draw. Both the consumed byte count and the charged input lengths are exact. -/
theorem collection_cost (p fuel : ℕ) (s : State) (w : World) :
    let result := execute p fuel s w
    let draws := result.2.length
    draws ≤ fuel ∧
    result.1.phase.consumed.length = s.phase.consumed.length + draws*CanonicalByteSampler.byteCount p ∧
    inputWork result.2 = draws*s.phase.pending.input.length := by
  induction fuel generalizing s with
  | zero => simp [execute,inputWork]
  | succ fuel ih =>
    by_cases done : s.remaining = 0
    · simp [execute,done,inputWork]
    · let next := advance p s (CanonicalTranscriptSampler.executePrefix p 1 s.phase w).1
      obtain ⟨count,consumed,paid⟩ := ih next
      have kept : next.phase.pending = s.phase.pending := (NativeFieldVector.advance_header p s w).1
      have bytes : next.phase.consumed.length = s.phase.consumed.length + CanonicalByteSampler.byteCount p := consumed_step p s w
      rw [kept] at paid
      rw [bytes] at consumed
      simp only [execute,done,ite_false,NativeFieldObservationScope.trial_log,List.singleton_append,List.length_cons]
      change _ ≤ fuel+1 ∧ _ ∧ s.phase.pending.input.length+inputWork (execute p fuel next w).2 = _
      simp only [Nat.add_mul,Nat.one_mul]
      exact ⟨Nat.succ_le_succ count,by simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using consumed,
        by rw [paid,Nat.add_comm]⟩

/-- Complete or suspended field phase, counting the initial start event and
both receipt observations exactly when the phase finishes. -/
theorem field_cost (p fuel : ℕ) (transcript : Transcript) (label : Input) (count : ℕ) (w : World) :
    let initial := NativeFieldVector.initial (NativeTranscript.beginField transcript label p count).run.1 count
    let result := execute p fuel initial w
    let draws := result.2.length
    let receiptBytes := (NativeTranscript.utf8 "HasteBoots consumed field bytes v1").length + draws*CanonicalByteSampler.byteCount p
    let log := (run (NativeFieldVector.request p fuel transcript label count) w).run.2
    log.length = 1+draws+(if result.1.remaining = 0 then 2 else 0) ∧
    observationWork log = (1+draws)*(1+initial.phase.pending.input.length) +
      (if result.1.remaining = 0 then 2*(1+receiptBytes) else 0) := by
  intro initial result draws receiptBytes log
  obtain ⟨_,consumed,paid⟩ := collection_cost p fuel initial w
  change result.1.phase.consumed.length = 0+draws*CanonicalByteSampler.byteCount p at consumed
  change inputWork result.2 = draws*initial.phase.pending.input.length at paid
  simp only [Nat.zero_add] at consumed
  have keys := congrArg Prod.snd (NativeFieldVector.run_request p fuel transcript label count w)
  change log = .start initial.phase.pending.input :: (result.2 ++ (NativeFieldVector.finishExecute w result.1).2) at keys
  rw [keys]
  by_cases done : result.1.remaining = 0
  · simp only [NativeFieldVector.finishExecute,done,ite_true,NativeTranscript.finishField,ObservationReplay.run_bind,
      NativeTranscript.receipt,NativeTranscript.query,WriterT.run_mk,CanonicalTranscriptSampler.run_pure,List.append_nil]
    change _ ∧ ( _ + (initial.phase.pending.input.length + inputWork (result.2 ++ _)) = _)
    rw [ClosedByteMachineRootBudget.inputWork_append,paid]
    simp only [List.length_cons,List.length_append,List.length_nil,inputWork,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,NativeParentLedgerPools.inputOf,consumed,Nat.add_zero,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    dsimp only [receiptBytes,draws]
    constructor <;> omega
  · simp only [NativeFieldVector.finishExecute,done,ite_false,List.append_nil,List.length_cons]
    change _ ∧ (_ + (initial.phase.pending.input.length + inputWork result.2) = _)
    rw [paid]
    dsimp only [draws]
    simp only [List.length_cons,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.add_zero]
    constructor <;> omega

theorem index_cost (transcript : Transcript) (label : Input) (domain count : NativeUsizeMessage.Usize) (w : World) :
    let log := (run (NativeIndexRequest.request transcript label domain count) w).run.2
    let key := NativeTranscript.requestInput (NativeIndexRequest.prepare transcript domain) label (count.val*8)
    log.length = (if NativeIndexRequest.check domain count then 2 else 0) ∧
    observationWork log = (if NativeIndexRequest.check domain count then 2*(1+key.length) else 0) := by
  intro log key
  cases checked : NativeIndexRequest.check domain count with
  | false =>
    simp only [log,NativeIndexRequest.invalid_request transcript label domain count w (by simp [checked])]
    exact ⟨rfl,rfl⟩
  | true =>
    simp only [log,NativeIndexRequest.run_request _ _ _ _ w checked]
    constructor
    · rfl
    · change 2+(key.length+(key.length+0)) = 2*(1+key.length)
      omega

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSamplingCost
