module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding
public import FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs
public import FormalProof4FHE.HasteBoots.NativePrimeIndexExtension
public import FormalProof4FHE.HasteBoots.NativeGoldPackedChallengeMeaning
public import FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant
import all Init.Data.String.Defs
@[expose] public section

/-! The final key switch's separate native public-input challenge phases. Collector and
raw matrix-pair records are shared; the public-input label and schedule remain
literal. Pending draws resume without restarting or adding another header. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchSampling
open NativeGoldNttRelationSampling (Request Draw Compression Step Result sample step Checked step_spec)
open NativeUsizeMessage (Usize)
open NativeTranscript (Transcript Observation)
open NativeFields (goldilocksModulus)
open InputIndexedOracle (World)
open OracleProgram (Program bind run)

def request (width : Usize) (parent : Transcript) : Request :=
  ⟨parent,NativeTranscript.utf8 "canonical key-switch public input challenges",width⟩

def compress (width : Usize) (fuel : ℕ) : ℕ → Compression → Program Result
  | 0,progress => .pure (.done progress)
  | remaining+1,progress =>
      let request := request width progress.parent
      bind (sample fuel request) (fun status => match step progress request status with
        | .suspended state => .pure (.suspended progress request state remaining)
        | .invalid draw => .pure (.invalid progress draw)
        | .next after => compress width fuel remaining after)

def resumeCompression (width : Usize) (fuel extra remaining : ℕ) (progress : Compression) (request : Request)
    (state : NativeFieldVector.State) : Program Result :=
  bind (NativeFieldVector.drive goldilocksModulus extra state) (fun status => match step progress request status with
    | .suspended state => .pure (.suspended progress request state remaining)
    | .invalid draw => .pure (.invalid progress draw)
    | .next after => compress width fuel remaining after)

inductive Trace (width : Usize) (fuel : ℕ) (world : World) : ℕ → Compression → Result → List Observation → Prop
  | done (before : Compression) : Trace width fuel world 0 before (.done before) []
  | stopped (remaining : ℕ) (before : Compression) (status : NativeFieldVector.Status) (log : List Observation)
      (executed : (run (sample fuel (request width before.parent)) world).run = (status,log))
      (result : Result)
      (stopped : match step before (request width before.parent) status with
        | .next _ => False
        | .suspended state => result = .suspended before (request width before.parent) state remaining
        | .invalid draw => result = .invalid before draw) : Trace width fuel world (remaining+1) before result log
  | passed (remaining : ℕ) (before after : Compression) (status : NativeFieldVector.Status)
      (log later : List Observation) (result : Result)
      (executed : (run (sample fuel (request width before.parent)) world).run = (status,log))
      (advanced : step before (request width before.parent) status = .next after)
      (tail : Trace width fuel world remaining after result later) : Trace width fuel world (remaining+1) before result (log++later)

theorem compress_trace (width : Usize) (fuel count : ℕ) (before : Compression) (world : World) :
    Trace width fuel world count before (run (compress width fuel count before) world).run.1
      (run (compress width fuel count before) world).run.2 := by
  induction count generalizing before with
  | zero => exact .done before
  | succ count ih =>
      let current := (run (sample fuel (request width before.parent)) world).run
      have currentAt : (run (sample fuel (request width before.parent)) world).run = (current.1,current.2) := rfl
      cases stepped : step before (request width before.parent)
          current.1 with
      | suspended state =>
          simpa only [compress,current,OracleProgram.run_bind,ObservationReplay.run_bind,stepped,run,CanonicalTranscriptSampler.run_pure,List.append_nil] using
            (Trace.stopped (width := width) (fuel := fuel) (world := world) count before current.1 current.2 currentAt
              (.suspended before (request width before.parent) state count) (by rw [stepped]))
      | invalid draw =>
          simpa only [compress,current,OracleProgram.run_bind,ObservationReplay.run_bind,stepped,run,CanonicalTranscriptSampler.run_pure,List.append_nil] using
            (Trace.stopped (width := width) (fuel := fuel) (world := world) count before current.1 current.2 currentAt
              (.invalid before draw) (by rw [stepped]))
      | next after =>
          simpa only [compress,current,OracleProgram.run_bind,ObservationReplay.run_bind,stepped,run,CanonicalTranscriptSampler.run_pure] using
            (Trace.passed count before after current.1 current.2 _ _ currentAt stepped (ih after))

theorem Trace.completed {width : Usize} {fuel : ℕ} {world : World} {count : ℕ} {before : Compression}
    {result : Result} {log : List Observation} (trace : Trace width fuel world count before result log)
    (after : Compression) (done : result = .done after) :
    after.entries.length = before.entries.length+count ∧
      ∀ entry ∈ after.entries, entry ∈ before.entries ∨ Checked fuel world entry := by
  induction trace with
  | done progress => cases done; exact ⟨by omega,fun _ member => Or.inl member⟩
  | stopped remaining progress status log executed result stopped =>
      cases computed : step progress (request width progress.parent) status <;> simp_all
  | passed remaining progress next status log later result executed advanced tail ih =>
      obtain ⟨state,parent,pair,statusAt,paired,same⟩ := step_spec progress next _ status advanced
      obtain ⟨length,members⟩ := ih done
      subst next
      refine ⟨by simp only [List.length_append,List.length_singleton] at length; omega,?_⟩
      intro entry member
      rcases members entry member with old | checked
      · rcases List.mem_append.mp old with old | added
        · exact Or.inl old
        · have same := List.mem_singleton.mp added
          subst entry
          exact Or.inr ⟨by rw [← statusAt]; exact congrArg Prod.fst executed,paired⟩
      · exact Or.inr checked

theorem Trace.requests {width : Usize} {fuel : ℕ} {world : World} {count : ℕ} {before : Compression}
    {result : Result} {log : List Observation} (trace : Trace width fuel world count before result log)
    (after : Compression) (done : result = .done after) :
    ∀ entry ∈ after.entries, entry ∈ before.entries ∨
      (entry.1.request.label = NativeTranscript.utf8 "canonical key-switch public input challenges" ∧ entry.1.request.count = width) := by
  induction trace with
  | done progress => cases done; exact fun _ member => Or.inl member
  | stopped remaining progress status log executed result stopped =>
      cases computed : step progress (request width progress.parent) status <;> simp_all
  | passed remaining progress next status log later result executed advanced tail ih =>
      obtain ⟨_,_,_,_,_,same⟩ := step_spec progress next _ status advanced
      intro entry member
      rcases ih done entry member with old | checked
      · rw [same] at old
        rcases List.mem_append.mp old with old | added
        · exact Or.inl old
        · cases List.mem_singleton.mp added
          exact Or.inr ⟨rfl,rfl⟩
      · exact Or.inr checked


theorem Trace.entries_prefix {width : Usize} {fuel : ℕ} {world : World} {count : ℕ} {before : Compression}
    {result : Result} {log : List Observation} (trace : Trace width fuel world count before result log)
    (after : Compression) (done : result = .done after) :
    ∃ suffix, after.entries = before.entries ++ suffix := by
  induction trace with
  | done progress => cases done; exact ⟨[], by simp⟩
  | stopped remaining progress status log executed result stopped =>
    cases computed : step progress (request width progress.parent) status <;> simp_all
  | passed remaining progress next status log later result executed advanced tail ih =>
    obtain ⟨state, parent, pair, _, _, same⟩ := step_spec progress next _ status advanced
    obtain ⟨suffix, appended⟩ := ih done
    refine ⟨⟨⟨request width progress.parent, state, parent⟩, pair⟩ :: suffix, ?_⟩
    rw [appended, same, List.append_assoc, List.singleton_append]

/-- A draw's original transcript parent belongs to exactly the compression
state containing all preceding entries at that ordinal. -/
theorem Trace.entry_parent {width : Usize} {fuel : ℕ} {world : World} {count : ℕ} {before : Compression}
    {result : Result} {log : List Observation} (trace : Trace width fuel world count before result log)
    (after : Compression) (done : result = .done after) :
    ∀ (ordinal : ℕ) (entry : Draw × NativeGoldCoefficientsQuery.Pair),
      before.entries.length ≤ ordinal → after.entries[ordinal]? = some entry →
      ∃ prior : Compression,
        prior.entries = after.entries.take ordinal ∧ prior.entries.length = ordinal ∧
        entry.1.request = request width prior.parent ∧
        NativeTranscriptExtension.Extends before.parent prior.parent := by
  induction trace with
  | done progress =>
    cases done
    intro ordinal entry lower atEntry
    have inside := (List.getElem?_eq_some_iff.mp atEntry).1
    omega
  | stopped remaining progress status log executed result stopped =>
    cases computed : step progress (request width progress.parent) status <;> simp_all
  | passed remaining progress next status log later result executed advanced tail ih =>
    obtain ⟨state, parent, pair, statusAt, _, same⟩ := step_spec progress next _ status advanced
    intro ordinal entry lower atEntry
    by_cases first : ordinal = progress.entries.length
    · subst ordinal
      obtain ⟨suffix, appended⟩ := tail.entries_prefix after done
      have original : after.entries =
          progress.entries ++ ⟨⟨request width progress.parent, state, parent⟩, pair⟩ :: suffix := by
        rw [appended, same, List.append_assoc, List.singleton_append]
      have atHead : after.entries[progress.entries.length]? =
          some ⟨⟨request width progress.parent, state, parent⟩, pair⟩ := by
        rw [original, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
      refine ⟨progress, ?_, rfl, ?_, NativeTranscriptExtension.Extends.refl _⟩
      · rw [original]
        simp
      · rw [Option.some.inj (atEntry.symm.trans atHead)]
    · have nextCount : next.entries.length ≤ ordinal := by
        rw [same, List.length_append, List.length_singleton]
        omega
      obtain ⟨prior, entries, size, requested, extension⟩ := ih done ordinal entry nextCount atEntry
      have collected := (congrArg Prod.fst executed).trans statusAt
      have extended := NativePrimeIndexExtension.prime_finished goldilocksModulus fuel progress.parent .vector
        (NativeTranscript.utf8 "canonical key-switch public input challenges") width world
        (by decide +kernel) state parent collected
      have advanceParent : NativeTranscriptExtension.Extends progress.parent next.parent := by
        rw [same]
        exact extended
      exact ⟨prior, entries, size, requested, advanceParent.trans extension⟩

/-- Each completed receipt precedes the request in every later entry. -/
theorem Trace.ordered_receipts {width : Usize} {fuel : ℕ} {world : World} {count : ℕ} {before : Compression}
    {result : Result} {log : List Observation} (trace : Trace width fuel world count before result log)
    (after : Compression) (done : result = .done after) :
    ∀ i j, before.entries.length ≤ i → i < j → ∀ left right : Draw × NativeGoldCoefficientsQuery.Pair,
      after.entries[i]? = some left → after.entries[j]? = some right →
      NativeTranscriptExtension.Extends left.1.after right.1.request.before := by
  induction trace with
  | done progress =>
    cases done
    intro i j lower less left right leftAt rightAt
    have upper := (List.getElem?_eq_some_iff.mp rightAt).1
    omega
  | stopped remaining progress status log executed result stopped =>
    cases computed : step progress (request width progress.parent) status <;> simp_all
  | passed remaining progress next status log later result executed advanced tail ih =>
    intro i j lower less left right leftAt rightAt
    obtain ⟨state, parent, pair, _, _, same⟩ := step_spec progress next _ status advanced
    have nextCount : next.entries.length = progress.entries.length + 1 := by
      rw [same, List.length_append, List.length_singleton]
    by_cases head : i = progress.entries.length
    · obtain ⟨suffix, appended⟩ := tail.entries_prefix after done
      have finalEntries : after.entries =
          progress.entries ++ (⟨request width progress.parent, state, parent⟩, pair) :: suffix := by
        rw [appended, same, List.append_assoc, List.singleton_append]
      have leftSame : left = (⟨request width progress.parent, state, parent⟩, pair) := by
        rw [head, finalEntries] at leftAt
        simpa using leftAt.symm
      obtain ⟨prior, _, _, requested, extension⟩ := tail.entry_parent after done j right (by omega) rightAt
      rw [leftSame, requested]
      change NativeTranscriptExtension.Extends parent prior.parent
      exact (congrArg (fun base : Transcript => NativeTranscriptExtension.Extends base prior.parent)
        (congrArg Compression.parent same)).mp extension
    · exact ih done i j (by omega) less left right leftAt rightAt

/-- Every new completed entry retains its actual sampler observations in
the enclosing compression trace. -/
theorem Trace.completed_observed {width : Usize} {fuel : ℕ} {world : World} {count : ℕ} {before : Compression}
    {result : Result} {log : List Observation} (trace : Trace width fuel world count before result log)
    (after : Compression) (done : result = .done after) :
    ∀ entry ∈ after.entries, entry ∈ before.entries ∨ (run (sample fuel entry.1.request) world).run.2.Sublist log := by
  induction trace with
  | done progress => cases done; exact fun _ member => Or.inl member
  | stopped remaining progress status log executed result stopped =>
    cases computed : step progress (request width progress.parent) status <;> simp_all
  | passed remaining progress next status log later result executed advanced tail ih =>
    obtain ⟨_,_,_,_,_,same⟩ := step_spec progress next _ status advanced
    intro entry member
    rcases ih done entry member with old | observed
    · rw [same] at old
      rcases List.mem_append.mp old with old | added
      · exact Or.inl old
      · have equal := List.mem_singleton.mp added
        subst entry
        right
        rw [executed]
        exact List.sublist_append_left _ _
    · exact Or.inr (observed.trans (List.sublist_append_right _ _))

/-- Recover the original first positive read for a completed compression
request in a containing program, including partial prequeries. -/
theorem completed_first_read {A : Type} (program : Program A) (world : World)
    (fuel : ℕ) (entry : Draw × NativeGoldCoefficientsQuery.Pair)
    (checked : Checked fuel world entry)
    (observed : (run (sample fuel entry.1.request) world).run.2.Sublist (run program world).run.2)
    (positive : entry.1.request.count.val ≠ 0) :
    let phase := NativePrimeRequest.phase goldilocksModulus entry.1.request.before .vector
      entry.1.request.label entry.1.request.count
    Nonempty (ProgramFirstStreamRead.First program world phase.pending.input) := by
  intro phase
  obtain ⟨raw, executed, _, logs⟩ := NativeFieldReceipt.finished_origin goldilocksModulus fuel
    entry.1.request.count.val (NativePrimeRequest.prepare entry.1.request.before .vector)
    entry.1.request.label world entry.1.state entry.1.after checked.1
  have included : raw.Sublist (run (sample fuel entry.1.request) world).run.2 := by
    change raw.Sublist (run (NativeFieldVector.request goldilocksModulus fuel
      (NativePrimeRequest.prepare entry.1.request.before .vector)
      entry.1.request.label entry.1.request.count.val) world).run.2
    rw [logs]
    exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
  have source : NativeFieldCollectorLogs.Source goldilocksModulus phase
      entry.1.request.count.val entry.1.state world (run program world).run.2 := by
    refine ⟨fuel, congrArg Prod.fst executed, ?_⟩
    rw [show (NativeFieldVector.execute goldilocksModulus fuel
      (NativeFieldVector.initial phase entry.1.request.count.val) world).2 = raw from congrArg Prod.snd executed]
    exact included.trans observed
  have complete : entry.1.state.remaining = 0 := by
    have finished : (run (NativeFieldVector.request goldilocksModulus fuel
        (NativePrimeRequest.prepare entry.1.request.before .vector)
        entry.1.request.label entry.1.request.count.val) world).run.1 =
      .finished entry.1.state entry.1.after := checked.1
    have status := NativeFieldVector.request_status goldilocksModulus fuel
      (NativePrimeRequest.prepare entry.1.request.before .vector)
      entry.1.request.label entry.1.request.count.val world
    rw [finished] at status
    exact status
  exact NativeFieldCollectorLogs.first program source complete positive (by decide +kernel)

/-- The collector phase of a retained public-input compression request. -/
def phase (request : Request) : NativeTranscript.FieldPhase :=
  NativePrimeRequest.phase goldilocksModulus request.before .vector request.label request.count

/-- Eventual completion with a matrix that erases the given table. -/
def erases (request : Request) (small : 2 * request.count.val ≤ goldilocksModulus)
    {n : ℕ} (table : MatrixFold.Cube (n+1) → Fin request.count.val → NativeFields.Goldilocks)
    (world : World) : Prop :=
  ∃ fuel, (NativeFieldVectorLaw.values goldilocksModulus fuel request.count.val (phase request) world).elim False
    (fun points => MatrixFold.foldFirst
      (PackedSumcheckRound.challengePair (NativePackedInterpolation.nodes goldilocksModulus small) points) table = 0)

/-- A completed native pair erasing a table witnesses the canonical
rejection-sampling event with its exact original collector budget. -/
theorem completed_erases (world : World) (fuel : ℕ) (entry : Draw × NativeGoldCoefficientsQuery.Pair)
    (checked : Checked fuel world entry)
    (positive : entry.1.request.count.val ≠ 0)
    (square : entry.1.request.count.val * entry.1.request.count.val < 2^64)
    (small : 2 * entry.1.request.count.val ≤ goldilocksModulus)
    {n : ℕ} (table : MatrixFold.Cube (n+1) → Fin entry.1.request.count.val → NativeFields.Goldilocks)
    (zero : MatrixFold.foldFirst (NativeGoldPackedMeaning.pairValue entry.1.request.count.val entry.2) table = 0) :
    erases entry.1.request small table world := by
  let request := entry.1.request
  let width := request.count.val
  let words (index : Fin width) := entry.1.values[index.val]?.getD 0
  have exactWords := NativePrimeRequest.finished_gold_exact fuel request.before .vector request.label
    request.count world entry.1.state entry.1.after checked.1
  have length : entry.1.values.length = width := by
    simpa only [Draw.values, List.length_map] using exactWords.1
  have listed : List.ofFn words = entry.1.values := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using length.symm
    · intro index _ inside
      simp only [words, List.getElem_ofFn, List.getElem?_eq_getElem inside, Option.getD_some]
  have wordValue (index : Fin width) :
      NativeFieldRepresentation.goldValue (words index) =
        (entry.1.state.values[index.val]?.getD 0 : NativeFields.Goldilocks) := by
    have inside : index.val < entry.1.state.values.length := by rw [exactWords.1]; exact index.isLt
    have canonical := (exactWords.2 _ (List.getElem_mem inside)).1
    simp only [words, Draw.values, List.getElem?_map, List.getElem?_eq_getElem inside, Option.map_some,
      Option.getD_some, NativeFieldRepresentation.goldValue, canonical]
  have matrix := NativeGoldPackedChallengeMeaning.semantic width words positive square small entry.2
    (listed.symm ▸ checked.2)
  have sampled : NativeFieldVectorLaw.values goldilocksModulus fuel width (phase request) world =
      some (fun index : Fin width => (entry.1.state.values[index.val]?.getD 0 : NativeFields.Goldilocks)) :=
    NativeFieldVectorLaw.finished_values goldilocksModulus fuel width
      (NativePrimeRequest.prepare request.before .vector) request.label world entry.1.state entry.1.after checked.1
  refine ⟨fuel, ?_⟩
  change (NativeFieldVectorLaw.values goldilocksModulus fuel width (phase request) world).elim False _
  rw [sampled]
  change MatrixFold.foldFirst _ table = 0
  have pointEq : (fun index : Fin width => (entry.1.state.values[index.val]?.getD 0 : NativeFields.Goldilocks)) =
      (fun index => NativeFieldRepresentation.goldValue (words index)) := funext (fun index => (wordValue index).symm)
  rw [pointEq]
  rw [← matrix]
  exact zero

open MeasureTheory ProbabilityTheory in
/-- Conditional erasure bound at the original first positive read,
after completing all earlier receipt keys on the replay prefix. -/
theorem conditional_erases {A Cfg Payload : Type} (program : Program A) (world : World)
    (request : Request)
    (first : ProgramFirstStreamRead.First program world (phase request).pending.input)
    (frames : List TranscriptFrame.Frame) (framed : request.before.input = TranscriptFrame.encodeMany frames)
    (enc : MerkleOracle.Encoding InputIndexedOracle.Input NativeRootMessage.Digest Payload)
    (dummy : NativeRootMessage.Digest) (shape : Cfg → BinaryTree.Skeleton)
    (small : 2 * request.count.val ≤ goldilocksModulus)
    {n : ℕ} (table : MatrixFold.Cube (n+1) → Fin request.count.val → NativeFields.Goldilocks)
    (nonzero : table ≠ 0) :
    let past := ReceiptCandidateCompletion.extend (fun other => OracleProgram.runPrefix first.position program other)
    let fiber := {other | (past other).run = (past world).run}
    (InputIndexedOracle.law[|fiber]) {other | erases request small table other} ≤
      (((2 * request.count.val - 1 : ℕ) : ENNReal) / Fintype.card NativeFields.Goldilocks)^request.count.val := by
  let packed : NativeGoldPackedZeroVerifier.Request := ⟨.first request.count.val, request.before, request.label, request.count⟩
  obtain ⟨expanded, encoded⟩ := NativeGoldPackedZeroFieldInvariant.pending_framed packed frames framed
  exact NativeGoldPackedZeroFieldInvariant.conditional_event_at_first_read program world packed first
    expanded encoded enc dummy shape small table nonzero _ (fun _ _ hit => hit)

/-- The four-lane Goldilocks erasure rate lies below the native budget. -/
theorem width_four_erasure_rate :
    ((7 : ENNReal) / Fintype.card NativeFields.Goldilocks)^4 ≤ (1 : ENNReal) / 2^244 := by
  have rate : ((7 : NNReal) / Fintype.card NativeFields.Goldilocks)^4 ≤ (1 : NNReal) / 2^244 := by
    rw [← NNReal.coe_le_coe]
    norm_num [NativeFields.goldilocks_card, NativeFields.goldilocksModulus]
  have cast := ENNReal.coe_le_coe.mpr rate
  push_cast [ENNReal.coe_div] at cast
  exact cast

end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchSampling
