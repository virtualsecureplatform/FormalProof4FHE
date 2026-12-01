module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchSampling
public import FormalProof4FHE.HasteBoots.ReceiptSequence
public import FormalProof4FHE.HasteBoots.OrderedReceiptMatching
public import FormalProof4FHE.HasteBoots.ReceiptDigestFixation
public import FormalProof4FHE.HasteBoots.NativeExactCodec
import all Init.Data.String.Defs
@[expose] public section

/-! The native known-input compression trace appends one receipt per completed
draw. The receipt suffix at each draw retains order and multiplicity. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchReceiptSequence
open NativeGoldNttRelationSampling (Draw Compression Result sample step step_spec)
open NativeGoldKeySwitchSampling (Trace request phase)
open NativeTranscript (Observation)
open ReceiptSequence (Framed)
open ReceiptFrameView (frames)
open InputIndexedOracle (Input World)
open NativeTranscript (Transcript utf8)
open NativeUsizeMessage (Usize)
open TranscriptFrame (Frame encodeMany littleEndian)
open OracleProgram (run)
noncomputable section

def label : Input := utf8 "canonical key-switch public input challenges"

def requestFrames (width : Usize) : List Frame :=
  [⟨1,utf8 "typed request kind",TypedFieldRequest.kindBytes .vector⟩,
   ⟨1,utf8 "field challenge kind",utf8 "prime vector"⟩,
   ⟨4,label,littleEndian 16 NativeFields.goldilocksModulus ++ littleEndian 8 width.val⟩]

def receiptFrame (world : World) (state : NativeFieldVector.State) : Frame :=
  ⟨5,label,(NativeTranscript.receipt world state.phase.consumed).run.1⟩

theorem request_valid (width : Usize) : ∀ frame ∈ requestFrames width, TranscriptFrame.Valid frame := by
  intro frame member
  simp only [requestFrames,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl
  · unfold TranscriptFrame.Valid
    decide +kernel
  · unfold TranscriptFrame.Valid
    decide +kernel
  · constructor
    · change label.length < TranscriptFrame.lengthLimit
      decide +kernel
    · simp only [List.length_append,TranscriptFrame.littleEndian_length]
      decide +kernel

theorem receipt_valid (world : World) (state : NativeFieldVector.State) : TranscriptFrame.Valid (receiptFrame world state) := by
  constructor
  · change label.length < TranscriptFrame.lengthLimit
    decide +kernel
  · change (NativeTranscript.receipt world state.phase.consumed).run.1.length < _
    rw [NativeTranscript.receipt_length]
    decide +kernel

theorem encode_append (first later : List Frame) :
    encodeMany (first++later) = encodeMany first ++ encodeMany later := by
  induction first with
  | nil => rfl
  | cons frame rest ih => simp only [List.cons_append,encodeMany,ih,List.append_assoc]

theorem pending_input (width : Usize) (parent : Transcript) :
    (NativePrimeRequest.phase NativeFields.goldilocksModulus parent .vector label width).pending.input =
      parent.input ++ encodeMany (requestFrames width) := by
  change (NativePrimeRequest.prepare parent .vector).input ++ TranscriptFrame.encode _ = _
  rw [NativePrimeRequest.prepare_input]
  simp only [requestFrames,encodeMany,List.append_assoc,List.append_nil]

theorem finish_input (phase : NativeTranscript.FieldPhase) (world : World) :
    (NativeTranscript.finishField world phase).run.1.input = phase.pending.input ++
      TranscriptFrame.encode ⟨5,phase.label,(NativeTranscript.receipt world phase.consumed).run.1⟩ := rfl

theorem finished (width : Usize) (fuel : ℕ) (parent : Transcript) (world : World)
    (state : NativeFieldVector.State) (next : Transcript)
    (computed : (run (NativeGoldNttRelationSampling.sample fuel (NativeGoldKeySwitchSampling.request width parent)) world).run.1 = .finished state next) :
    next.input = parent.input ++ encodeMany (requestFrames width ++ [receiptFrame world state]) ∧ next.profile = parent.profile := by
  obtain ⟨raw,executed,done,_⟩ := NativeFieldReceipt.finished_origin NativeFields.goldilocksModulus fuel width.val
    (NativePrimeRequest.prepare parent .vector) label world state next computed
  have fields := NativeTranscriptExtension.execute_fields NativeFields.goldilocksModulus fuel
    (NativeFieldVector.initial (NativePrimeRequest.phase NativeFields.goldilocksModulus parent .vector label width) width.val) world
  have stateAt : (NativeFieldVector.execute NativeFields.goldilocksModulus fuel
      (NativeFieldVector.initial (NativePrimeRequest.phase NativeFields.goldilocksModulus parent .vector label width) width.val) world).1 = state :=
    congrArg Prod.fst executed
  rw [stateAt] at fields
  change state.phase.pending = (NativePrimeRequest.phase NativeFields.goldilocksModulus parent .vector label width).pending ∧
    state.phase.label = label at fields
  constructor
  · rw [done,finish_input,fields.1,fields.2,pending_input,encode_append]
    simp only [receiptFrame,encodeMany,List.append_nil,List.append_assoc]
  · rw [done]
    change state.phase.pending.profile = parent.profile
    rw [fields.1]
    rfl


abbrev Entry := Draw × NativeGoldCoefficientsQuery.Pair

def frame (world : World) (entry : Entry) : Frame := receiptFrame world entry.1.state

theorem pending (width : Usize) (parent : Transcript) (framed : Framed parent) :
    Framed (NativePrimeRequest.phase NativeFields.goldilocksModulus parent .vector label width).pending ∧
    frames (NativePrimeRequest.phase NativeFields.goldilocksModulus parent .vector label width).pending.input = frames parent.input := by
  have appended := ReceiptSequence.append parent _ (requestFrames width) framed
    (request_valid width) (pending_input width parent)
  simpa [requestFrames] using appended

theorem finished_frames (width : Usize) (fuel : ℕ) (parent : Transcript) (world : World)
    (state : NativeFieldVector.State) (next : Transcript) (framed : Framed parent)
    (computed : (run (sample fuel (request width parent)) world).run.1 = .finished state next) :
    Framed next ∧ frames next.input = frames parent.input ++ [receiptFrame world state] := by
  have appended := ReceiptSequence.append parent next (requestFrames width++[receiptFrame world state]) framed
    (by
      intro entry member
      rcases List.mem_append.mp member with requested | receipt
      · exact request_valid width entry requested
      · cases List.mem_singleton.mp receipt
        exact receipt_valid world state)
    (finished width fuel parent world state next computed).1
  simpa [requestFrames,receiptFrame] using appended

theorem trace {width : Usize} {fuel : ℕ} {world : World} {count : ℕ} {before : Compression}
    {result : Result} {log : List Observation} (executed : Trace width fuel world count before result log)
    (after : Compression) (done : result = .done after) :
    Framed before.parent → ∃ suffix : List Entry, after.entries = before.entries ++ suffix ∧ suffix.length = count ∧
      Framed after.parent ∧ frames after.parent.input = frames before.parent.input ++ suffix.map (frame world) ∧
      ∀ index : Fin count, ∃ entry, suffix[index.val]? = some entry ∧
        frames ((phase entry.1.request).pending).input = frames before.parent.input ++ (suffix.take index.val).map (frame world) := by
  induction executed with
  | done progress =>
    intro framed
    cases done
    refine ⟨[],by simp,rfl,framed,by simp,?_⟩
    exact fun index => Fin.elim0 index
  | stopped remaining progress status log executed result stopped =>
    cases computed : step progress (request width progress.parent) status <;> simp_all
  | passed remaining progress next status log later result executed advanced tail ih =>
    intro framed
    obtain ⟨state,parent,pair,statusAt,paired,same⟩ := step_spec progress next _ status advanced
    have collected := (congrArg Prod.fst executed).trans statusAt
    have first := finished_frames width fuel progress.parent world state parent framed collected
    have nextFrames : Framed next.parent ∧ frames next.parent.input = frames progress.parent.input ++ [receiptFrame world state] := by
      simpa only [same] using first
    obtain ⟨suffix,entries,length,finalFramed,finalFrames,phases⟩ := ih done nextFrames.1
    let head : Entry := (⟨request width progress.parent,state,parent⟩,pair)
    refine ⟨head::suffix,?_,by simp only [List.length_cons,length],finalFramed,?_,?_⟩
    · rw [entries,same]
      simp only [head,List.append_assoc,List.singleton_append]
    · rw [finalFrames,nextFrames.2]
      simp only [List.map_cons,List.append_assoc,List.singleton_append,frame,head]
    · intro index
      by_cases zero : index.val = 0
      · refine ⟨head,by simp only [zero,List.getElem?_cons_zero],?_⟩
        change frames (NativePrimeRequest.phase NativeFields.goldilocksModulus progress.parent .vector label width).pending.input = _
        rw [(pending width progress.parent framed).2,zero]
        simp only [List.take_zero,List.map_nil,List.append_nil]
      · let laterIndex : Fin remaining := ⟨index.val-1,by have := index.isLt; omega⟩
        obtain ⟨entry,atEntry,entryFrames⟩ := phases laterIndex
        have position : index.val = laterIndex.val+1 := by dsimp only [laterIndex]; omega
        refine ⟨entry,?_,?_⟩
        · rw [position,List.getElem?_cons_succ]
          exact atEntry
        · rw [entryFrames,nextFrames.2,position,List.take_succ_cons,List.map_cons]
          simp only [frame,head,List.append_assoc,List.singleton_append]


theorem ordered {width : Usize} {fuel : ℕ} {world : World} {count : ℕ} {before : Compression}
    {result : Result} {log : List Observation}
    (executed : Trace width fuel world count before result log) (after : Compression) (done : result = .done after)
    (framed : Framed before.parent) (index : Fin count) (entry : Entry)
    (atEntry : after.entries[before.entries.length + index.val]? = some entry) :
    index.val ≤ (after.entries.drop before.entries.length).length ∧
      frames (phase entry.1.request).pending.input = frames before.parent.input ++
        ((after.entries.drop before.entries.length).take index.val).map (frame world) := by
  obtain ⟨suffix, entries, length, _, _, phases⟩ := trace executed after done framed
  obtain ⟨actual, actualAt, actualFrames⟩ := phases index
  have afterAt : after.entries[before.entries.length + index.val]? = some actual := by
    rw [entries, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact actualAt
  have same := Option.some.inj (atEntry.symm.trans afterAt)
  constructor
  · rw [entries, List.drop_left, length]
    exact Nat.le_of_lt index.isLt
  · rw [same, entries, List.drop_left]
    exact actualFrames

/-- Matching pending bytes and native ordinals match the earlier receipt suffixes,
even when their enclosing transcripts have arbitrary receipt prefixes. -/
theorem matching (before otherBefore : Transcript) (world other : World) (left right : List Entry)
    (ordinal : ℕ) (input otherInput : Input) (leftBound : ordinal ≤ left.length) (rightBound : ordinal ≤ right.length)
    (leftFrames : frames input = frames before.input ++ (left.take ordinal).map (frame world))
    (rightFrames : frames otherInput = frames otherBefore.input ++ (right.take ordinal).map (frame other))
    (same : input = otherInput) :
    (left.take ordinal).map (frame world) = (right.take ordinal).map (frame other) := by
  have whole := leftFrames.symm.trans ((congrArg frames same).trans rightFrames)
  have lengths := congrArg List.length whole
  simp only [List.length_append, List.length_map, List.length_take,
    Nat.min_eq_left leftBound, Nat.min_eq_left rightBound] at lengths
  exact OrderedReceiptMatching.suffix_equal _ _ _ _ (by omega) whole

theorem earlier_frame {world other : World} {left right : List Entry} {i ordinal : ℕ}
    (matched : (left.take ordinal).map (frame world) = (right.take ordinal).map (frame other))
    (earlier : i < ordinal) {leftEntry rightEntry : Entry}
    (leftAt : left[i]? = some leftEntry) (rightAt : right[i]? = some rightEntry) :
    frame world leftEntry = frame other rightEntry := by
  have selected := congrArg (fun entries : List Frame => entries[i]?) matched
  simp only [List.getElem?_map, List.getElem?_take, earlier, ite_true, leftAt, rightAt, Option.map_some] at selected
  exact Option.some.inj selected

/-- The literal known-input attachment resets the completed-draw count.
Only receipt frames increment the count within the compression suffix. -/
def bindingFrame (message : Input) : Frame :=
  ⟨1, utf8 "canonical key-switch known input v1", message⟩

/-- The binding encodes two fixed-size digests followed by the exact
prefix-coded row of public reference words. -/
def bindingCodec : NativePrefixCodec.Codec
    (NativeRootMessage.Digest × NativeRootMessage.Digest × NativeLookupRequestWire.Row) :=
  NativePrefixCodec.product NativeByteCodec.digest
    (NativePrefixCodec.product NativeByteCodec.digest NativeLookupRequestWire.rowCodec)

theorem bindingCodec_encode (context root : NativeRootMessage.Digest) (words : NativeLookupRequestWire.Row) :
    bindingCodec.encode (context, root, words) =
      List.ofFn context ++ (List.ofFn root ++ NativeLookupRequestWire.rowCodec.encode words) := rfl

theorem bindingCodec_exact (context root : NativeRootMessage.Digest) (words : NativeLookupRequestWire.Row) :
    NativeExactCodec.read bindingCodec (List.ofFn context ++ (List.ofFn root ++ NativeLookupRequestWire.rowCodec.encode words)) =
      some (context, root, words) := by
  rw [←bindingCodec_encode, NativeExactCodec.read_encode]

def countStep (state : Option (Frame × ℕ)) (entry : Frame) : Option (Frame × ℕ) :=
  if entry.kind = 1 ∧ entry.label = utf8 "canonical key-switch known input v1" then some (entry, 0)
  else state.map (fun result => (result.1, result.2 + if entry.kind = 5 then 1 else 0))

def scan (input : Input) : Option (Frame × ℕ) :=
  (TranscriptFrame.decodeAll input).bind (fun entries => entries.foldl countStep none)

theorem scanned_member (input : Input) (header : Frame) (ordinal : ℕ)
    (scanned : scan input = some (header, ordinal)) :
    ∃ decoded, TranscriptFrame.decodeAll input = some decoded ∧ header ∈ decoded := by
  have retains (entries : List Frame) (start : Option (Frame × ℕ))
      (finished : entries.foldl countStep start = some (header, ordinal)) :
      header ∈ entries ∨ start.map Prod.fst = some header := by
    induction entries generalizing start with
    | nil =>
      exact Or.inr (congrArg (Option.map Prod.fst) finished)
    | cons entry entries ih =>
      rcases ih (countStep start entry) finished with member | inherited
      · exact Or.inl (List.mem_cons_of_mem _ member)
      · unfold countStep at inherited
        split at inherited
        · exact Or.inl (List.mem_cons.mpr (Or.inl (Option.some.inj inherited).symm))
        · right
          simpa [Option.map_map, Function.comp_def] using inherited
  unfold scan at scanned
  obtain ⟨decoded, parsed, finished⟩ := Option.bind_eq_some_iff.mp scanned
  exact ⟨decoded, parsed, (retains decoded none finished).resolve_right (by simp)⟩

theorem scan_append (before after : Transcript) (suffix : List Frame)
    (old : Framed before) (valid : ∀ entry ∈ suffix, TranscriptFrame.Valid entry)
    (bytes : after.input = before.input ++ encodeMany suffix) :
    scan after.input = suffix.foldl countStep (scan before.input) := by
  obtain ⟨earlier, decoded⟩ := old
  obtain ⟨earlierValid, earlierBytes⟩ := TranscriptFrame.decodeAll_sound _ _ decoded
  have whole : TranscriptFrame.decodeAll after.input = some (earlier ++ suffix) := by
    rw [bytes, earlierBytes, ← encode_append]
    apply TranscriptFrame.decodeAll_encodeMany
    intro entry member
    exact (List.mem_append.mp member).elim (earlierValid entry) (valid entry)
  simp only [scan, whole, decoded, Option.bind_some, List.foldl_append]

theorem scan_request (width : Usize) (parent : Transcript) (framed : Framed parent) :
    scan (phase (request width parent)).pending.input = scan parent.input := by
  change scan (NativePrimeRequest.phase NativeFields.goldilocksModulus parent .vector label width).pending.input = scan parent.input
  rw [scan_append parent _ (requestFrames width) framed (request_valid width) (pending_input width parent)]
  have typed : utf8 "typed request kind" ≠ utf8 "canonical key-switch known input v1" := by decide +kernel
  have prime : utf8 "field challenge kind" ≠ utf8 "canonical key-switch known input v1" := by decide +kernel
  cases scan parent.input <;> simp [requestFrames, countStep, typed, prime]

theorem scan_finished (width : Usize) (fuel : ℕ) (parent : Transcript) (world : World)
    (state : NativeFieldVector.State) (next : Transcript) (framed : Framed parent)
    (computed : (run (sample fuel (request width parent)) world).run.1 = .finished state next) :
    scan next.input = (scan parent.input).map (fun result => (result.1, result.2 + 1)) := by
  let pending := (phase (request width parent)).pending
  have bytes : next.input = pending.input ++ encodeMany [receiptFrame world state] := by
    rw [(finished width fuel parent world state next computed).1, encode_append]
    change _ = (NativePrimeRequest.phase NativeFields.goldilocksModulus parent .vector label width).pending.input ++ _
    rw [pending_input width parent, List.append_assoc]
  have pendingFramed := (NativeGoldKeySwitchReceiptSequence.pending width parent framed).1
  rw [scan_append pending next [receiptFrame world state] pendingFramed
    (by intro entry member; cases List.mem_singleton.mp member; exact receipt_valid world state) bytes]
  change _ = _
  simp only [List.foldl_cons, List.foldl_nil, show scan pending.input = scan parent.input from scan_request width parent framed]
  cases scan parent.input <;> simp [countStep, receiptFrame]

theorem scan_trace {width : Usize} {fuel : ℕ} {world : World} {count : ℕ} {before : Compression}
    {result : Result} {log : List Observation}
    (executed : Trace width fuel world count before result log) (after : Compression) (done : result = .done after) :
    Framed before.parent → ∀ header start, scan before.parent.input = some (header, start) →
    ∀ index : Fin count, ∀ entry : Entry,
      after.entries[before.entries.length + index.val]? = some entry →
      scan (phase entry.1.request).pending.input = some (header, start + index.val) := by
  induction executed with
  | done progress => intro _ _ _ _ index; exact Fin.elim0 index
  | stopped remaining progress status log executed result stopped =>
    cases computed : step progress (request width progress.parent) status <;> simp_all
  | passed remaining progress next status log later result executed advanced tail ih =>
    intro framed header start scanned index entry atEntry
    obtain ⟨state, parent, pair, statusAt, _, same⟩ := step_spec progress next _ status advanced
    have collected := (congrArg Prod.fst executed).trans statusAt
    by_cases zero : index.val = 0
    · obtain ⟨suffix, appended⟩ := tail.entries_prefix after done
      have entries : after.entries = progress.entries ++ (⟨request width progress.parent, state, parent⟩, pair) :: suffix := by
        rw [appended, same, List.append_assoc, List.singleton_append]
      rw [zero, Nat.add_zero, entries, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at atEntry
      cases atEntry
      rw [scan_request width progress.parent framed, scanned, zero, Nat.add_zero]
    · let laterIndex : Fin remaining := ⟨index.val - 1, by have := index.isLt; omega⟩
      have position : index.val = laterIndex.val + 1 := by dsimp [laterIndex]; omega
      have length : next.entries.length = progress.entries.length + 1 := by
        rw [same, List.length_append, List.length_singleton]
      have laterAt : after.entries[next.entries.length + laterIndex.val]? = some entry := by
        rw [length, show progress.entries.length + 1 + laterIndex.val = progress.entries.length + index.val by omega]
        exact atEntry
      have nextFramed : Framed next.parent := by
        rw [same]
        exact (finished_frames width fuel progress.parent world state parent framed collected).1
      have nextScan : scan next.parent.input = some (header, start + 1) := by
        rw [same]
        change scan parent.input = _
        rw [scan_finished width fuel progress.parent world state parent framed collected, scanned]
        rfl
      rw [ih done nextFramed header (start + 1) nextScan laterIndex entry laterAt]
      congr 2
      omega

theorem traced {fuel : ℕ} {world : World} {entry : Entry}
    (checked : NativeGoldNttRelationSampling.Checked fuel world entry) :
    FieldConsumedReplay.Traced NativeFields.goldilocksModulus entry.1.state := by
  obtain ⟨_, executed, _, _⟩ := NativeFieldReceipt.finished_origin NativeFields.goldilocksModulus fuel
    entry.1.request.count.val (NativePrimeRequest.prepare entry.1.request.before .vector)
    entry.1.request.label world entry.1.state entry.1.after checked.1
  have stateAt := congrArg Prod.fst executed
  dsimp only at stateAt
  rw [←stateAt]
  exact FieldConsumedReplay.execute _ _ _ _ (FieldConsumedReplay.initial _ _ _ rfl)

/-- Once both payloads are named in the common prefix, matching receipt frames
fix the original raw matrix pair outside the prefix receipt collision event. -/
theorem pair_on_fiber {A : Type} {past : World → NativeTranscript.Execution A}
    (replay : ObservationReplay.Replayable past) (world other : World)
    {fuel otherFuel : ℕ} {left right : Entry}
    (checked : NativeGoldNttRelationSampling.Checked fuel world left)
    (otherChecked : NativeGoldNttRelationSampling.Checked otherFuel other right)
    (leftNamed : left.1.state.phase.consumed ∈ ReceiptPayloadView.payloads (past world).run.2)
    (rightNamed : right.1.state.phase.consumed ∈ ReceiptPayloadView.payloads (past other).run.2)
    (fiber : (ReceiptCandidateCompletion.extend past other).run = (ReceiptCandidateCompletion.extend past world).run)
    (sameFrame : frame world left = frame other right) :
    right.2 = left.2 ∨ ReceiptDigestFixation.Collision (past world).run.2 world := by
  have messages := congrArg TranscriptFrame.Frame.message sameFrame
  rcases ReceiptDigestFixation.coefficients_on_fiber replay world other NativeFields.goldilocksModulus
      (by decide +kernel) left.1.state right.1.state (traced checked) (traced otherChecked)
      leftNamed rightNamed fiber (ReceiptDigestFixation.receipt_digest_equal _ _ _ _ messages) with values | collision
  · apply Or.inl
    have words : right.1.values = left.1.values := congrArg (List.map NativePrimeRequest.goldWord) values
    have pairs := otherChecked.2
    rw [words, checked.2] at pairs
    exact Option.some.inj pairs.symm
  · exact Or.inr collision

end
end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchReceiptSequence
