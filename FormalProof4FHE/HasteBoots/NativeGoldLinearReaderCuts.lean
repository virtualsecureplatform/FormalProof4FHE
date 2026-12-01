module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearReaders
public import FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs
public import FormalProof4FHE.HasteBoots.NativeFieldReceipt
import all Init.Data.String.Defs
@[expose] public section

/-! Actual ordered linear readers expose the original collector and its
first positive containing-program read. Positive count follows from the
native pair constructor. Literal binding sources retain their ordered first
owner entries. No independent collector log, first-read certificate or
fresh/uniform matrix-query premise is supplied to the derived result. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts
open NativeGoldLinearReaders (Reader)
open NativeGoldNttRelationSampling (Compression Draw sample)
open NativeTranscript (Transcript Observation FieldPhase utf8)
open NativeTranscriptExtension (Extends)
open NativeUsizeMessage (Usize)
open InputIndexedOracle (World)
open OracleProgram (Program run runPrefix)
noncomputable section
variable {width : Usize} {fuel : ℕ} {world : World} {base : Transcript}
  {after : Compression} {log : List Observation} {ordinal : ℕ}

def phase (reader : Reader width fuel world base after log ordinal) : FieldPhase :=
  NativePrimeRequest.phase NativeFields.goldilocksModulus reader.entry.1.request.before .vector
    reader.entry.1.request.label reader.entry.1.request.count

theorem phase_eq (reader : Reader width fuel world base after log ordinal) :
    phase reader = NativePrimeRequest.phase NativeFields.goldilocksModulus reader.prior.parent .vector
      (utf8 "packed linear independent challenges") width := by
  rw [phase,reader.requested]
  rfl

theorem values_length (reader : Reader width fuel world base after log ordinal) :
    reader.entry.1.values.length = width.val := by
  have length := (NativePrimeRequest.finished_gold_exact fuel reader.entry.1.request.before .vector
    reader.entry.1.request.label reader.entry.1.request.count world reader.entry.1.state reader.entry.1.after reader.checked.1).1
  simpa only [Draw.values,List.length_map,reader.requested,NativeGoldLinearSampling.request] using length

theorem geometry (reader : Reader width fuel world base after log ordinal) :
    width.val ≠ 0 ∧ width.val*width.val < 2^64 ∧ 2*width.val < 2^64 := by
  have paired := reader.checked.2
  have valid : ¬(reader.entry.1.values.length = 0 ∨
      ¬reader.entry.1.values.length*reader.entry.1.values.length < 2^64 ∨
      ¬2*reader.entry.1.values.length < 2^64) := by
    intro invalid
    simp only [NativeGoldPackedChallengePair.challengePair,invalid,ite_true] at paired
    contradiction
  rw [values_length reader] at valid
  tauto

theorem complete (reader : Reader width fuel world base after log ordinal) : reader.entry.1.state.remaining = 0 := by
  have finished : (run (NativeFieldVector.request NativeFields.goldilocksModulus fuel
      (NativePrimeRequest.prepare reader.entry.1.request.before .vector)
      reader.entry.1.request.label reader.entry.1.request.count.val) world).run.1 =
      .finished reader.entry.1.state reader.entry.1.after := reader.checked.1
  have status := NativeFieldVector.request_status NativeFields.goldilocksModulus fuel
    (NativePrimeRequest.prepare reader.entry.1.request.before .vector)
    reader.entry.1.request.label reader.entry.1.request.count.val world
  rw [finished] at status
  exact status

theorem collector (reader : Reader width fuel world base after log ordinal) :
    NativeFieldCollectorLogs.Source NativeFields.goldilocksModulus (phase reader)
      reader.entry.1.request.count.val reader.entry.1.state world log := by
  obtain ⟨raw,executed,_,logs⟩ := NativeFieldReceipt.finished_origin NativeFields.goldilocksModulus fuel
    reader.entry.1.request.count.val (NativePrimeRequest.prepare reader.entry.1.request.before .vector)
    reader.entry.1.request.label world reader.entry.1.state reader.entry.1.after reader.checked.1
  refine ⟨fuel,congrArg Prod.fst executed,?_⟩
  have included : raw.Sublist (run (sample fuel reader.entry.1.request) world).run.2 := by
    change raw.Sublist (run (NativeFieldVector.request NativeFields.goldilocksModulus fuel
      (NativePrimeRequest.prepare reader.entry.1.request.before .vector)
      reader.entry.1.request.label reader.entry.1.request.count.val) world).run.2
    rw [logs]
    exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
  have actual : (NativeFieldVector.execute NativeFields.goldilocksModulus fuel
      (NativeFieldVector.initial (phase reader) reader.entry.1.request.count.val) world).2 = raw :=
    congrArg Prod.snd executed
  rw [actual]
  exact included.trans reader.observed

theorem first {A : Type} (program : Program A) (reader : Reader width fuel world base after log ordinal)
    (observed : log.Sublist (run program world).run.2) :
    Nonempty (ProgramFirstStreamRead.First program world (phase reader).pending.input) := by
  apply NativeFieldCollectorLogs.first program (NativeFieldCollectorLogs.mono (collector reader) observed) (complete reader)
  · simpa only [reader.requested,NativeGoldLinearSampling.request] using (geometry reader).1
  · decide +kernel

theorem first_fresh {A : Type} (program : Program A) (reader : Reader width fuel world base after log ordinal)
    (first : ProgramFirstStreamRead.First program world (phase reader).pending.input) :
    FreshShakeTail.Fresh (NativeShakeKernel.observed (runPrefix first.position program world).run.2 world)
      (phase reader).pending.input 0 :=
  CausalStreamExposure.firstRead_fresh OracleProgramMachine.step (runPrefix first.position program world).run
    _ first.selected world 0

theorem sources (state : Transcript) (keys : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source)
    (relations : NativeGoldLinearWire.Relations)
    (reader : Reader width fuel world base after log ordinal)
    (framed : NativeTranscriptFraming.Framed state)
    (fits : TranscriptFrame.Valid ⟨1,NativeGoldLinearMessage.label,NativeGoldLinearWire.payload keys relations⟩)
    (incoming : Extends (NativeGoldLinearWire.append state keys relations) base) :
    keys.val.Sublist (NativeParentLedger.direct (phase reader).pending.input) := by
  rw [phase_eq]
  exact NativeGoldLinearSourceReadCut.prime_pending state reader.prior.parent keys relations framed fits (incoming.trans reader.parent)
    NativeFields.goldilocksModulus .vector (utf8 "packed linear independent challenges") width (by decide +kernel)

def AtFirst {A : Type} (program : Program A) (keys : List NativeCanonicalLookupWire.Source)
    (reader : Reader width fuel world base after log ordinal) : Prop :=
    ∃ first : ProgramFirstStreamRead.First program world (phase reader).pending.input,
      (keys.map (fun key => (key,SourceHistoryOwnerLog.selected
        (runPrefix first.position program world).run.2 key.1 key.2))).Sublist
          (ProgramSourceReadCut.entries program first.position world) ∧
      FreshShakeTail.Fresh (NativeShakeKernel.observed (runPrefix first.position program world).run.2 world)
        (phase reader).pending.input 0 ∧
      ∀ key ∈ keys, SourceHistoryOwnerLog.selected (run program world).run.2 key.1 key.2 =
        SourceHistoryOwnerLog.selected (runPrefix first.position program world).run.2 key.1 key.2

theorem at_first {A : Type} (dummy : NativeRootMessage.Digest) (program : Program A)
    (state : Transcript) (keys : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source)
    (relations : NativeGoldLinearWire.Relations)
    (reader : Reader width fuel world base after log ordinal)
    (framed : NativeTranscriptFraming.Framed state)
    (fits : TranscriptFrame.Valid ⟨1,NativeGoldLinearMessage.label,NativeGoldLinearWire.payload keys relations⟩)
    (incoming : Extends (NativeGoldLinearWire.append state keys relations) base)
    (observed : log.Sublist (run program world).run.2) :
    AtFirst program keys.val reader := by
  obtain ⟨first⟩ := first program reader observed
  have included := (sources state keys relations reader framed fits incoming).trans (ProgramSourceReadCut.direct_sourceKeys
    (runPrefix first.position program world).run.2 (phase reader).pending.input)
  refine ⟨first,?_,first_fresh program reader first,?_⟩
  · rw [ProgramSourceReadCut.first_entries first]
    exact included.map _
  · intro key member
    apply ProgramSourceReadCut.resolved dummy first key
    rw [←ProgramSourceReadCut.sourceKeys_eq_native dummy]
    exact included.subset member

end
end FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts
