module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace
public import FormalProof4FHE.HasteBoots.ReceiptDigestTargets
public import FormalProof4FHE.HasteBoots.FieldConsumedReplay
import all Init.Data.String.Defs
@[expose] public section

/-! Chronological ancestry of the actual linear compression entries. Native
phase order is kept separate from the first-read order of their raw inputs.
Receipts are the actual completed collector outputs, including rejected bytes. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage
open NativeGoldNttRelationSampling (Draw Compression Result sample step step_spec)
open NativeGoldLinearSampling (Trace request)
open NativeGoldLinearReaders (Reader)
open NativeGoldLinearReaderCuts (phase)
open NativeTranscript (Transcript Observation)
open NativeTranscriptExtension (Extends)
open NativeTranscriptFraming (Framed)
open NativeUsizeMessage (Usize)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem ordered {width : Usize} {fuel : ℕ} {world : World} {count : ℕ} {before : Compression}
    {result : Result} {log : List Observation} (trace : Trace width fuel world count before result log)
    (after : Compression) (done : result = .done after) :
    ∀ i j, before.entries.length ≤ i → i < j → ∀ left right : Draw × NativeGoldCoefficientsQuery.Pair,
      after.entries[i]? = some left → after.entries[j]? = some right → Extends left.1.after right.1.request.before := by
  induction trace with
  | done progress =>
    cases done
    intro i j lower less left right leftAt rightAt
    have upper := (List.getElem?_eq_some_iff.mp rightAt).choose
    omega
  | stopped remaining progress status log executed result stopped =>
    cases computed : step progress (request width progress.parent) status <;> simp_all
  | passed remaining progress next status log later result executed advanced tail ih =>
    intro i j lower less left right leftAt rightAt
    obtain ⟨state,parent,pair,statusAt,paired,same⟩ := step_spec progress next _ status advanced
    have nextCount : next.entries.length = progress.entries.length+1 := by rw [same,List.length_append,List.length_singleton]
    by_cases head : i = progress.entries.length
    · obtain ⟨suffix,appended⟩ := NativeGoldLinearReaders.entries_prefix tail after done
      have finalEntries : after.entries = progress.entries ++ (⟨request width progress.parent,state,parent⟩,pair)::suffix := by
        rw [appended,same]
        simp only [List.append_assoc,List.singleton_append]
      have leftSame : left = (⟨request width progress.parent,state,parent⟩,pair) := by
        rw [head,finalEntries] at leftAt
        simpa using leftAt.symm
      have upper := (List.getElem?_eq_some_iff.mp rightAt).choose
      obtain ⟨reader⟩ := NativeGoldLinearReaders.readers tail after done j (by omega) upper
      have rightSame := Option.some.inj (reader.atEntry.symm.trans rightAt)
      rw [leftSame,←rightSame,reader.requested]
      change Extends parent reader.prior.parent
      exact (congrArg (fun base : Transcript => Extends base reader.prior.parent)
        (congrArg Compression.parent same)).mp reader.parent
    · exact ih done i j (by omega) less left right leftAt rightAt

theorem fields {width : Usize} {fuel : ℕ} {world : World} {base : Transcript} {after : Compression}
    {log : List Observation} {ordinal : ℕ} (reader : Reader width fuel world base after log ordinal) :
    reader.entry.1.state.phase.pending = (phase reader).pending ∧
      reader.entry.1.state.phase.label = NativeGoldLinearPhaseFrames.label := by
  obtain ⟨budget,computed,_⟩ := NativeGoldLinearReaderCuts.collector reader
  have fields := NativeTranscriptExtension.execute_fields NativeFields.goldilocksModulus budget
    (NativeFieldVector.initial (phase reader) reader.entry.1.request.count.val) world
  rw [computed] at fields
  refine ⟨fields.1,?_⟩
  rw [fields.2,phase,reader.requested]
  rfl

theorem finished {width : Usize} {fuel : ℕ} {world : World} {base : Transcript} {after : Compression}
    {log : List Observation} {ordinal : ℕ} (reader : Reader width fuel world base after log ordinal) :
    reader.entry.1.after = (NativeTranscript.finishField world reader.entry.1.state.phase).run.1 := by
  obtain ⟨_,_,finished,_⟩ := NativeFieldReceipt.finished_origin NativeFields.goldilocksModulus fuel
    reader.entry.1.request.count.val (NativePrimeRequest.prepare reader.entry.1.request.before .vector)
    reader.entry.1.request.label world reader.entry.1.state reader.entry.1.after reader.checked.1
  exact finished

theorem traced {width : Usize} {fuel : ℕ} {world : World} {base : Transcript} {after : Compression}
    {log : List Observation} {ordinal : ℕ} (reader : Reader width fuel world base after log ordinal) :
    FieldConsumedReplay.Traced NativeFields.goldilocksModulus reader.entry.1.state := by
  obtain ⟨budget,computed,_⟩ := NativeGoldLinearReaderCuts.collector reader
  rw [←computed]
  exact FieldConsumedReplay.execute _ _ _ _ (FieldConsumedReplay.initial _ _ _ rfl)

theorem receipt_output {width : Usize} {fuel : ℕ} {world : World} {base : Transcript} {after : Compression}
    {log : List Observation} {ordinal : ℕ} (reader : Reader width fuel world base after log ordinal) :
    Observation.output (NativeReceiptPrefixView.key reader.entry.1.state.phase.consumed) 0
      (InputIndexedOracle.bytes world (NativeReceiptPrefixView.key reader.entry.1.state.phase.consumed) 0 64) ∈ log := by
  obtain ⟨raw,_,_,logs⟩ := NativeFieldReceipt.finished_origin NativeFields.goldilocksModulus fuel
    reader.entry.1.request.count.val (NativePrimeRequest.prepare reader.entry.1.request.before .vector)
    reader.entry.1.request.label world reader.entry.1.state reader.entry.1.after reader.checked.1
  apply reader.observed.subset
  change _ ∈ (run (NativeFieldVector.request NativeFields.goldilocksModulus fuel
    (NativePrimeRequest.prepare reader.entry.1.request.before .vector) reader.entry.1.request.label reader.entry.1.request.count.val) world).run.2
  rw [logs]
  apply List.mem_append_right
  change _ ∈ (NativeTranscript.receipt world reader.entry.1.state.phase.consumed).run.2
  rw [NativeTranscript.receipt_observations]
  exact List.mem_cons_of_mem _ List.mem_cons_self

theorem pending_extension (width : Usize) (parent : Transcript) :
    Extends parent (NativePrimeRequest.phase NativeFields.goldilocksModulus parent .vector
      NativeGoldLinearPhaseFrames.label width).pending :=
  (NativePrimeIndexExtension.prime_prepare parent .vector).trans
    (NativeTranscriptExtension.beginField _ _ _ _ (by decide +kernel))

theorem quoted {width : Usize} {fuel : ℕ} {world : World} {count : ℕ} {before : Compression}
    {result : Result} {traceLog history : List Observation}
    (trace : Trace width fuel world count before result traceLog) (after : Compression) (done : result = .done after)
    {i j : ℕ} (left : Reader width fuel world before.parent after history i)
    (right : Reader width fuel world before.parent after history j)
    (lower : before.entries.length ≤ i) (less : i < j) (framed : Framed (phase left).pending) :
    ReceiptFrameView.frame world left.entry.1.state.phase ∈ ReceiptFrameView.frames (phase right).pending.input := by
  obtain ⟨frames,bytes,valid⟩ := framed
  have decoded : TranscriptFrame.decodeAll left.entry.1.state.phase.pending.input = some frames := by
    rw [(fields left).1,bytes]
    exact TranscriptFrame.decodeAll_encodeMany frames valid
  have labelFits : left.entry.1.state.phase.label.length < TranscriptFrame.lengthLimit := by
    rw [(fields left).2]
    decide +kernel
  have ancestry := ordered trace after done i j lower less left.entry right.entry left.atEntry right.atEntry
  have pending : Extends right.entry.1.request.before (phase right).pending := by
    rw [NativeGoldLinearReaderCuts.phase_eq right,right.requested]
    exact pending_extension width right.prior.parent
  rw [finished left] at ancestry
  exact ReceiptFrameView.member world left.entry.1.state.phase _ frames decoded labelFits (ancestry.trans pending)

end
end FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage
