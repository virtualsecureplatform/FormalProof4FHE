module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView
public import FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts
@[expose] public section

/-! The actual sequential native sampler determines the last linear binding
and field-header ordinal of every original pending input. Parent extension
alone is not used as a substitute for the native frame grammar. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace
open NativeTranscript (Transcript Observation)
open NativeGoldNttRelationSampling (Compression Draw Result step step_spec)
open NativeGoldLinearSampling (Trace)
open NativeGoldLinearPhaseFrames (requestFrames receiptFrame label)
open NativeGoldLinearFrameView (scan)
open TranscriptFrame (Frame encodeMany)
open NativeUsizeMessage (Usize)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def Located (parent : Transcript) (binding : Frame) (ordinal : ℕ) : Prop :=
  ∃ frames : List Frame, parent.input = encodeMany frames ∧
    (∀ frame ∈ frames, TranscriptFrame.Valid frame) ∧ scan frames = some (binding,ordinal)

def pending (entry : Draw × NativeGoldCoefficientsQuery.Pair) : Transcript :=
  (NativePrimeRequest.phase NativeFields.goldilocksModulus entry.1.request.before .vector
    entry.1.request.label entry.1.request.count).pending

theorem fromInput {parent : Transcript} {binding : Frame} {ordinal : ℕ} (located : Located parent binding ordinal) :
    NativeGoldLinearFrameView.fromInput parent.input = some (binding,ordinal) := by
  obtain ⟨frames,bytes,valid,selected⟩ := located
  rw [bytes,NativeGoldLinearFrameView.from_encoded frames valid]
  exact selected

theorem bound (parent : Transcript) (keys : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source)
    (relations : NativeGoldLinearWire.Relations) (framed : NativeTranscriptFraming.Framed parent)
    (fits : TranscriptFrame.Valid (NativeGoldLinearFrameView.binding keys relations)) :
    Located (NativeGoldLinearWire.append parent keys relations) (NativeGoldLinearFrameView.binding keys relations) 0 := by
  obtain ⟨frames,bytes,valid⟩ := framed
  refine ⟨frames++[NativeGoldLinearFrameView.binding keys relations],
    NativeGoldLinearSourceReadCut.frames parent frames bytes keys relations,?_,NativeGoldLinearFrameView.scan_binding _ _ _⟩
  intro frame member
  rcases List.mem_append.mp member with old | added
  · exact valid frame old
  · cases List.mem_singleton.mp added; exact fits

theorem located_pending {parent : Transcript} {binding : Frame} {ordinal : ℕ}
    (located : Located parent binding ordinal) (width : Usize) :
    Located (NativePrimeRequest.phase NativeFields.goldilocksModulus parent .vector label width).pending binding (ordinal+1) := by
  obtain ⟨frames,bytes,valid,selected⟩ := located
  refine ⟨frames++requestFrames width,?_,?_,?_⟩
  · rw [NativeGoldLinearPhaseFrames.pending_input,bytes,NativeGoldLinearPhaseFrames.encode_append]
  · intro frame member
    rcases List.mem_append.mp member with old | added
    · exact valid frame old
    · exact NativeGoldLinearPhaseFrames.request_valid width frame added
  · rw [NativeGoldLinearFrameView.request_scan,selected]
    rfl

theorem finished {parent : Transcript} {binding : Frame} {ordinal : ℕ}
    (located : Located parent binding ordinal) (width : Usize) (fuel : ℕ) (world : World)
    (state : NativeFieldVector.State) (next : Transcript)
    (computed : (run (NativeGoldNttRelationSampling.sample fuel (NativeGoldLinearSampling.request width parent)) world).run.1 = .finished state next) :
    Located next binding (ordinal+1) := by
  obtain ⟨frames,bytes,valid,selected⟩ := located
  refine ⟨frames++(requestFrames width++[receiptFrame world state]),?_,?_,?_⟩
  · rw [(NativeGoldLinearPhaseFrames.finished width fuel parent world state next computed).1,bytes]
    simp only [NativeGoldLinearPhaseFrames.encode_append]
  · intro frame member
    rcases List.mem_append.mp member with old | added
    · exact valid frame old
    · rcases List.mem_append.mp added with request | receipt
      · exact NativeGoldLinearPhaseFrames.request_valid width frame request
      · cases List.mem_singleton.mp receipt; exact NativeGoldLinearPhaseFrames.receipt_valid world state
  · rw [NativeGoldLinearFrameView.completed_scan,selected]
    rfl

theorem completed {width : Usize} {fuel : ℕ} {world : World} {count : ℕ} {before : Compression}
    {result : Result} {log : List Observation} (trace : Trace width fuel world count before result log)
    (after : Compression) (done : result = .done after) (binding : Frame) :
    ∀ ordinal, Located before.parent binding ordinal → Located after.parent binding (ordinal+count) := by
  induction trace with
  | done progress => intro ordinal located; cases done; simpa only [Nat.add_zero] using located
  | stopped remaining progress status log executed result stopped =>
    cases computed : step progress (NativeGoldLinearSampling.request width progress.parent) status <;> simp_all
  | passed remaining progress next status log later result executed advanced tail ih =>
    intro ordinal located
    obtain ⟨state,parent,pair,statusAt,paired,same⟩ := step_spec progress next _ status advanced
    have nextLocated : Located next.parent binding (ordinal+1) := by
      rw [same]
      exact finished located width fuel world state parent ((congrArg Prod.fst executed).trans statusAt)
    simpa only [Nat.add_assoc,Nat.add_comm 1 remaining] using ih done (ordinal+1) nextLocated

theorem phases {width : Usize} {fuel : ℕ} {world : World} {count : ℕ} {before : Compression}
    {result : Result} {log : List Observation} (trace : Trace width fuel world count before result log)
    (after : Compression) (done : result = .done after) (binding : Frame) :
    ∀ ordinal, Located before.parent binding ordinal → ∀ index : Fin count,
      ∃ entry, after.entries[before.entries.length+index.val]? = some entry ∧ Located (pending entry) binding (ordinal+index.val+1) := by
  induction trace with
  | done progress => intro ordinal located index; exact Fin.elim0 index
  | stopped remaining progress status log executed result stopped =>
    cases computed : step progress (NativeGoldLinearSampling.request width progress.parent) status <;> simp_all
  | passed remaining progress next status log later result executed advanced tail ih =>
    intro ordinal located index
    obtain ⟨state,parent,pair,statusAt,paired,same⟩ := step_spec progress next _ status advanced
    have nextLocated : Located next.parent binding (ordinal+1) := by
      rw [same]
      exact finished located width fuel world state parent ((congrArg Prod.fst executed).trans statusAt)
    by_cases zero : index.val = 0
    · obtain ⟨suffix,appended⟩ := NativeGoldLinearReaders.entries_prefix tail after done
      have finalEntries : after.entries = progress.entries ++
          (⟨NativeGoldLinearSampling.request width progress.parent,state,parent⟩,pair)::suffix := by
        rw [appended,same]
        simp only [List.append_assoc,List.singleton_append]
      refine ⟨(⟨NativeGoldLinearSampling.request width progress.parent,state,parent⟩,pair),?_,?_⟩
      · rw [zero,Nat.add_zero,finalEntries]
        simp
      · rw [zero,Nat.add_zero]
        exact located_pending located width
    · let laterIndex : Fin remaining := ⟨index.val-1,by have := index.isLt; omega⟩
      obtain ⟨entry,atEntry,entryLocated⟩ := ih done (ordinal+1) nextLocated laterIndex
      have nextCount : next.entries.length = progress.entries.length+1 := by rw [same,List.length_append,List.length_singleton]
      have position : next.entries.length+laterIndex.val = progress.entries.length+index.val := by dsimp only [laterIndex]; omega
      have counter : ordinal+1+laterIndex.val+1 = ordinal+index.val+1 := by dsimp only [laterIndex]; omega
      exact ⟨entry,by rwa [position] at atEntry,by rwa [counter] at entryLocated⟩

theorem reader {width : Usize} {fuel : ℕ} {world : World} {count : ℕ} {before : Compression}
    {result : Result} {log : List Observation} (trace : Trace width fuel world count before result log)
    (after : Compression) (done : result = .done after) (binding : Frame) (ordinal : ℕ)
    (located : Located before.parent binding ordinal) (index : Fin count) {history : List Observation}
    (reader : NativeGoldLinearReaders.Reader width fuel world before.parent after history (before.entries.length+index.val)) :
    Located (NativeGoldLinearReaderCuts.phase reader).pending binding (ordinal+index.val+1) := by
  obtain ⟨entry,atEntry,entryLocated⟩ := phases trace after done binding ordinal located index
  have same := Option.some.inj (reader.atEntry.symm.trans atEntry)
  change Located (pending reader.entry) binding (ordinal+index.val+1)
  rw [same]
  exact entryLocated

end
end FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace
