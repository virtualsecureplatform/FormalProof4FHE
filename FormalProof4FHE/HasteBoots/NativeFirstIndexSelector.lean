module
public import FormalProof4FHE.HasteBoots.NativeIndexQuoteView
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchReceiptSequence
import all Init.Data.String.Defs
@[expose] public section

/-! Given the initial framed parent, select the first atomic index key
by traversing native frame headers up to the first kind-two frame. -/
namespace FormalProof4FHE.HasteBoots.NativeFirstIndexSelector
open InputIndexedOracle (Input World)
open NativeTranscript (Transcript)
open TranscriptFrame (Frame encodeMany)
open NativeTranscriptExtension (Extends)
noncomputable section

def beforeIndex : List Frame → Option (List Frame)
  | [] => none
  | head :: tail =>
    if head.kind = 2 then some [head] else (beforeIndex tail).map (head :: ·)

def select (base target : Input) : Option Input := do
  let before ← TranscriptFrame.decodeAll base
  let later ← TranscriptFrame.decodeAll target
  if later.take before.length = before then
    (beforeIndex (later.drop before.length)).map (fun found => encodeMany (before ++ found))
  else none

theorem beforeIndex_append (frontFrames suffix : List Frame) (index : Frame)
    (clean : ∀ frame ∈ frontFrames, frame.kind ≠ 2) (kind : index.kind = 2) :
    beforeIndex (frontFrames ++ index :: suffix) = some (frontFrames ++ [index]) := by
  induction frontFrames with
  | nil => simp only [List.nil_append, beforeIndex, kind, ite_true]
  | cons head tail ih =>
    have headClean := clean head List.mem_cons_self
    have rest := ih (fun frame mem => clean frame (List.mem_cons_of_mem head mem))
    simp only [List.cons_append, beforeIndex, headClean, ite_false, rest, Option.map_some]

/-- A certified extension may contain any native frame other than the
atomic challenge request header. -/
def NoIndex (before after : Transcript) : Prop :=
  ∃ suffix : List Frame, (∀ frame ∈ suffix, TranscriptFrame.Valid frame ∧ frame.kind ≠ 2) ∧
    after.input = before.input ++ encodeMany suffix ∧ after.profile = before.profile

theorem NoIndex.refl (state : Transcript) : NoIndex state state :=
  ⟨[], by simp, by simp [encodeMany], rfl⟩

theorem NoIndex.trans {first middle last : Transcript} (a : NoIndex first middle) (b : NoIndex middle last) :
    NoIndex first last := by
  obtain ⟨earlier, firstValid, firstInput, firstProfile⟩ := a
  obtain ⟨later, lastValid, lastInput, lastProfile⟩ := b
  refine ⟨earlier ++ later, ?_, ?_, lastProfile.trans firstProfile⟩
  · intro frame mem
    exact (List.mem_append.mp mem).elim (firstValid frame) (lastValid frame)
  · rw [lastInput, firstInput, SingleOpeningExposure.encodeMany_append, List.append_assoc]

theorem NoIndex.absorb (parent : Transcript) (frame : Frame) (valid : TranscriptFrame.Valid frame)
    (clean : frame.kind ≠ 2) :
    NoIndex parent (NativeTranscript.absorb parent frame.kind frame.label frame.message) :=
  ⟨[frame], by intro entry mem; cases List.mem_singleton.mp mem; exact ⟨valid, clean⟩,
    by simp only [NativeTranscript.absorb, encodeMany, List.append_nil], rfl⟩

/-- The selector finds the actual first index key in any framed descendant
of the first challenge header. -/
theorem select_of_lineage (base clean target : Transcript) (frame : Frame)
    (framed : NativeTranscriptFraming.Framed base) (noIndex : NoIndex base clean)
    (kind : frame.kind = 2) (valid : TranscriptFrame.Valid frame)
    (descendant : Extends (NativeTranscript.absorb clean frame.kind frame.label frame.message) target) :
    select base.input target.input = some (NativeTranscript.absorb clean frame.kind frame.label frame.message).input := by
  obtain ⟨before, baseInput, baseValid⟩ := framed
  obtain ⟨frontFrames, prefixValid, cleanInput, _⟩ := noIndex
  obtain ⟨suffix, suffixValid, targetInput, _⟩ := descendant
  have key : (NativeTranscript.absorb clean frame.kind frame.label frame.message).input =
      encodeMany (before ++ frontFrames ++ [frame]) := by
    rw [NativeTranscript.absorb, cleanInput, baseInput]
    simp only [SingleOpeningExposure.encodeMany_append, encodeMany, List.append_nil]
  have allBytes : target.input = encodeMany (before ++ (frontFrames ++ frame :: suffix)) := by
    rw [targetInput, key]
    rw [←SingleOpeningExposure.encodeMany_append, List.append_assoc, List.append_assoc, List.singleton_append]
  have allValid : ∀ entry ∈ before ++ (frontFrames ++ frame :: suffix), TranscriptFrame.Valid entry := by
    intro entry present
    rcases List.mem_append.mp present with old | new
    · exact baseValid entry old
    · rcases List.mem_append.mp new with retained | trailing
      · exact (prefixValid entry retained).1
      · rcases List.mem_cons.mp trailing with rfl | tail
        · exact valid
        · exact suffixValid entry tail
  rw [select, baseInput, allBytes, key]
  simp only [TranscriptFrame.decodeAll_encodeMany _ baseValid, TranscriptFrame.decodeAll_encodeMany _ allValid,
    Option.bind_eq_bind, Option.bind_some, List.take_left, ite_true, List.drop_left]
  rw [beforeIndex_append frontFrames suffix frame (fun entry mem => (prefixValid entry mem).2) kind]
  simp only [Option.map_some, List.append_assoc]

/-- Recover the entry bytes immediately before the first occurrence of a
designated protocol frame, using only the target's literal transcript. -/
def beforeMarker (marker : Frame) : List Frame → Option (List Frame)
  | [] => none
  | head :: tail => if head = marker then some [] else (beforeMarker marker tail).map (head :: ·)

def markedEntry (marker : Frame) (target : Input) : Option Input := do
  let frames ← TranscriptFrame.decodeAll target
  (beforeMarker marker frames).map encodeMany

def selectMarked (marker : Frame) (target : Input) : Option Input :=
  (markedEntry marker target).bind (fun entry => select entry target)

private theorem beforeMarker_append (marker : Frame) (before after : List Frame) (absent : marker ∉ before) :
    beforeMarker marker (before ++ marker :: after) = some before := by
  induction before with
  | nil => simp only [List.nil_append, beforeMarker, ite_true]
  | cons head tail ih =>
    have different : head ≠ marker := fun eq => absent (eq ▸ List.mem_cons_self)
    have absentTail : marker ∉ tail := fun mem => absent (List.mem_cons_of_mem head mem)
    simp only [List.cons_append, beforeMarker, different, ite_false, ih absentTail, Option.map_some]

theorem markedEntry_of_extension (marker : Frame) (entry target : Transcript)
    (valid : TranscriptFrame.Valid marker)
    (before : List Frame) (encoded : entry.input = encodeMany before)
    (validBefore : ∀ frame ∈ before, TranscriptFrame.Valid frame) (absent : marker ∉ before)
    (extension : Extends (NativeTranscript.absorb entry marker.kind marker.label marker.message) target) :
    markedEntry marker target.input = some entry.input := by
  obtain ⟨after, validAfter, targetInput, _⟩ := extension
  have frames : target.input = encodeMany (before ++ marker :: after) := by
    rw [targetInput, NativeTranscript.absorb, encoded, SingleOpeningExposure.encodeMany_append]
    simp only [encodeMany, List.append_assoc]
  have validFrames : ∀ frame ∈ before ++ marker :: after, TranscriptFrame.Valid frame := by
    intro frame present
    rcases List.mem_append.mp present with old | new
    · exact validBefore frame old
    · rcases List.mem_cons.mp new with rfl | tail
      · exact valid
      · exact validAfter frame tail
  rw [markedEntry, frames, TranscriptFrame.decodeAll_encodeMany _ validFrames]
  simp only [Option.bind_eq_bind, Option.bind_some, beforeMarker_append marker before after absent, Option.map_some, encoded]

theorem selectMarked_of_entry (marker : Frame) (entry target : Input) (earlier : Input)
    (marked : markedEntry marker target = some entry) (selected : select entry target = some earlier) :
    selectMarked marker target = some earlier := by
  simp only [selectMarked, marked, Option.bind_some, selected]

private theorem beforeMarker_decompose (marker : Frame) {frames entry : List Frame}
    (selected : beforeMarker marker frames = some entry) :
    ∃ tail, frames = entry ++ marker :: tail ∧ marker ∉ entry := by
  induction frames generalizing entry with
  | nil => simp [beforeMarker] at selected
  | cons head tail ih =>
    by_cases same : head = marker
    · simp only [beforeMarker, same, ite_true, Option.some.injEq] at selected
      subst head
      subst entry
      exact ⟨tail, rfl, List.not_mem_nil⟩
    · simp only [beforeMarker, same, ite_false] at selected
      obtain ⟨before, read, equal⟩ := Option.map_eq_some_iff.mp selected
      obtain ⟨after, split, absent⟩ := ih read
      subst entry
      exact ⟨after, by rw [split]; rfl, by simp [Ne.symm same, absent]⟩

private theorem beforeIndex_selected_prefix {frames found : List Frame}
    (selected : beforeIndex frames = some found) :
    found.IsPrefix frames ∧ found ≠ [] ∧ beforeIndex found = some found := by
  induction frames generalizing found with
  | nil => simp [beforeIndex] at selected
  | cons head tail ih =>
    by_cases kind : head.kind = 2
    · simp only [beforeIndex, kind, ite_true, Option.some.injEq] at selected
      subst found
      exact ⟨⟨tail, rfl⟩, List.cons_ne_nil _ _, by simp [beforeIndex, kind]⟩
    · simp only [beforeIndex, kind, ite_false] at selected
      obtain ⟨before, read, equal⟩ := Option.map_eq_some_iff.mp selected
      obtain ⟨⟨after, split⟩, _, fixed⟩ := ih read
      subst found
      exact ⟨⟨after, congrArg (head :: ·) split⟩, List.cons_ne_nil _ _, by simp [beforeIndex, kind, fixed]⟩

/-- The selected first index key contains the same first marker and index,
so applying the selector to that key selects the key itself. -/
theorem selectMarked_selected_self (marker : Frame) (target key : Input)
    (selected : selectMarked marker target = some key) :
    selectMarked marker key = some key := by
  obtain ⟨entry, marked, index⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨frames, parsed, marked⟩ := Option.bind_eq_some_iff.mp marked
  obtain ⟨before, beforeRead, entryEq⟩ := Option.map_eq_some_iff.mp marked
  obtain ⟨tail, framesEq, absent⟩ := beforeMarker_decompose marker beforeRead
  have valid := (TranscriptFrame.decodeAll_sound target frames parsed).1
  rw [framesEq] at valid
  have beforeValid : ∀ frame ∈ before, TranscriptFrame.Valid frame :=
    fun frame inside => valid frame (List.mem_append_left _ inside)
  subst entry
  rw [select, TranscriptFrame.decodeAll_encodeMany _ beforeValid, parsed, framesEq] at index
  simp only [Option.bind_eq_bind, Option.bind_some, List.take_left, ite_true, List.drop_left] at index
  obtain ⟨found, foundRead, keyEq⟩ := Option.map_eq_some_iff.mp index
  obtain ⟨foundPrefix, nonempty, fixed⟩ := beforeIndex_selected_prefix foundRead
  have foundValid : ∀ frame ∈ before ++ found, TranscriptFrame.Valid frame := by
    intro frame inside
    rcases List.mem_append.mp inside with inBefore | inFound
    · exact beforeValid frame inBefore
    · exact valid frame (List.mem_append_right _ (foundPrefix.subset inFound))
  have firstMarker : beforeMarker marker (before ++ found) = some before := by
    cases found with
    | nil => exact (nonempty rfl).elim
    | cons head rest =>
      obtain ⟨remaining, same⟩ := foundPrefix
      have headEq : head = marker := (List.cons.inj same).1
      subst head
      exact beforeMarker_append marker before rest absent
  subst key
  apply selectMarked_of_entry marker (encodeMany before)
  · simp only [markedEntry, TranscriptFrame.decodeAll_encodeMany _ foundValid, Option.bind_eq_bind, Option.bind_some, firstMarker, Option.map_some]
  · simp only [select, TranscriptFrame.decodeAll_encodeMany _ beforeValid, TranscriptFrame.decodeAll_encodeMany _ foundValid,
      Option.bind_eq_bind, Option.bind_some, List.take_left, ite_true, List.drop_left, fixed, Option.map_some]

/-- The original known-input compression rounds add field requests and
field receipts, leaving the first atomic index request available to select. -/
theorem compression {width : NativeUsizeMessage.Usize} {fuel count : ℕ} {world : World}
    {before : NativeGoldNttRelationSampling.Compression} {result : NativeGoldNttRelationSampling.Result}
    {log : List NativeTranscript.Observation}
    (trace : NativeGoldKeySwitchSampling.Trace width fuel world count before result log)
    (after : NativeGoldNttRelationSampling.Compression) (done : result = .done after) :
    NoIndex before.parent after.parent := by
  induction trace with
  | done progress => cases done; exact NoIndex.refl _
  | stopped remaining progress status log executed result stopped =>
    cases computed : NativeGoldNttRelationSampling.step progress (NativeGoldKeySwitchSampling.request width progress.parent) status <;> simp_all
  | passed remaining progress next status log later result executed advanced tail ih =>
    obtain ⟨state, parent, pair, statusAt, _, same⟩ :=
      NativeGoldNttRelationSampling.step_spec progress next _ status advanced
    have completed := (congrArg Prod.fst executed).trans statusAt
    have bytes := NativeGoldKeySwitchReceiptSequence.finished width fuel progress.parent world state parent completed
    have extended : NoIndex progress.parent next.parent := by
      rw [same]
      refine ⟨NativeGoldKeySwitchReceiptSequence.requestFrames width ++
        [NativeGoldKeySwitchReceiptSequence.receiptFrame world state], ?_, bytes.1, bytes.2⟩
      intro frame member
      rcases List.mem_append.mp member with req | receipt
      · refine ⟨NativeGoldKeySwitchReceiptSequence.request_valid width frame req, ?_⟩
        simp only [NativeGoldKeySwitchReceiptSequence.requestFrames, List.mem_cons, List.not_mem_nil, or_false] at req
        rcases req with rfl | rfl | rfl
        · decide
        · decide
        · change (4 : Fin 9) ≠ 2
          decide
      · obtain rfl := List.mem_singleton.mp receipt
        exact ⟨NativeGoldKeySwitchReceiptSequence.receipt_valid world state, by change (5 : Fin 9) ≠ 2; decide⟩
    exact extended.trans (ih done)

end
end FormalProof4FHE.HasteBoots.NativeFirstIndexSelector
