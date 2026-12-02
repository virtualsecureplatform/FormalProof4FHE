module
public import FormalProof4FHE.HasteBoots.NativeFinalColumnOverlapLifetime
public import FormalProof4FHE.HasteBoots.NativeGoldPbsFinalMarker
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import FormalProof4FHE.HasteBoots.OracleMaskCounting
@[expose] public section

/-! At the first known-input read, earlier reconstruction reads can only
supply fixed guesses for its ordered draw. Large histories are charged
using the same expected observation count as the first-read argument. -/
namespace FormalProof4FHE.HasteBoots.NativeFinalBackwardQuote
open InputIndexedOracle (Input World law)
open NativeTranscript (Observation)
open OracleProgram (Program run runPrefix)
open NativeFinalColumnOverlap (Draw)
open NativeFinalColumnOverlapLifetime (nativeDraw raw_conditional)
open MeasureTheory ProbabilityTheory OracleSpec OracleComp
noncomputable section

set_option exponentiation.threshold 1024 in
theorem uniform_draw_atom (guess : Draw) :
    Pr{let draw ← $ᵗ Draw}[draw = guess] = (1 : ENNReal) / 2^640 := by
  classical
  have singleton : Finset.univ.filter (fun draw : Draw => draw = guess) = {guess} := by ext draw; simp
  rw [SampleableType.prEvent_uniformSample, singleton, Finset.card_singleton, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]
  norm_num

def knownOffsets (history : List Observation) (key : Input) (count : ℕ) : Finset (Fin count) :=
  Finset.univ.filter fun index => CachedOracleResponse.shakeCoordinates key 0 count index ∈ ObservationReplay.footprint history

def returnedBytes (key : Input) (history : List Observation) : ℕ :=
  (history.map fun entry => match entry with
    | .output input _ values => if input = key then values.length else 0
    | _ => 0).sum

theorem returnedBytes_append (key : Input) (left right : List Observation) :
    returnedBytes key (left ++ right) = returnedBytes key left + returnedBytes key right := by
  simp [returnedBytes]

/-- Each known offset requires a returned byte from the same input.
Repeated reads and overlapping intervals can only increase the byte count. -/
theorem knownOffsets_card_le_returned (history : List Observation) (key : Input) (count : ℕ) :
    (knownOffsets history key count).card ≤ returnedBytes key history := by
  unfold returnedBytes
  classical
  induction history with
  | nil => simp [knownOffsets, ObservationReplay.footprint]
  | cons entry history ih =>
    have split : knownOffsets (entry :: history) key count =
        knownOffsets [entry] key count ∪ knownOffsets history key count := by
      ext index
      simp [knownOffsets, ObservationReplay.footprint, List.toFinset_cons]
    rw [split]
    apply (Finset.card_union_le _ _).trans
    simp only [List.map_cons, List.sum_cons]
    apply Nat.add_le_add _ ih
    cases entry with
    | start input => simp [knownOffsets, ObservationReplay.footprint, ObservationReplay.coordinates]
    | hash input values =>
      simp [knownOffsets, ObservationReplay.footprint, ObservationReplay.coordinates,
        CachedOracleResponse.shakeCoordinates]
    | output input offset values =>
      by_cases same : input = key
      · subst input
        let coordinates := ObservationReplay.coordinates (.output key offset values)
        have included : (knownOffsets [.output key offset values] key count).image
              (CachedOracleResponse.shakeCoordinates key 0 count) ⊆ coordinates := by
          intro coordinate member
          obtain ⟨index, known, rfl⟩ := Finset.mem_image.mp member
          simpa [knownOffsets, ObservationReplay.footprint, coordinates] using known
        calc
          _ = ((knownOffsets [.output key offset values] key count).image
              (CachedOracleResponse.shakeCoordinates key 0 count)).card :=
            (Finset.card_image_of_injective _ (CachedOracleResponse.shake_distinct key 0 count)).symm
          _ ≤ coordinates.card := Finset.card_le_card included
          _ ≤ values.length := Finset.card_image_le.trans (Finset.card_range _).le
          _ ≤ _ := by simp
      · simp [knownOffsets, ObservationReplay.footprint, ObservationReplay.coordinates,
          CachedOracleResponse.shakeCoordinates, same]

/-- Every quoted byte already present in the observation log must match. -/
def ObservedQuoteAgrees (history : List Observation) (key : Input) {count : ℕ}
    (target : Fin count → InputIndexedOracle.Byte) : Prop :=
  ∀ offset values, Observation.output key offset values ∈ history →
    ∀ i : Fin values.length, ∀ inside : offset + i.val < count,
      values[i.val] = target ⟨offset + i.val, inside⟩

theorem observed_quote_iff_compatible (history : List Observation) (key : Input) (world : World)
    {count : ℕ} (target : Fin count → InputIndexedOracle.Byte)
    (truthful : ObservationReplay.Agrees world history) :
    ObservedQuoteAgrees history key target ↔
      OracleMaskCounting.compatible (knownOffsets history key count)
        (InputIndexedOracle.block world key 0 count) target := by
  have byte (offset : ℕ) (values : Input) (member : Observation.output key offset values ∈ history)
      (i : Fin values.length) :
      InputIndexedOracle.shake world key (offset + i.val) = values[i.val] := by
    have matched := truthful _ member
    change List.ofFn (InputIndexedOracle.block world key offset values.length) = values at matched
    have atIndex := congrArg (fun xs : Input => xs[i.val]?) matched
    simpa only [List.getElem?_ofFn, i.isLt, dite_true, List.getElem?_eq_getElem, Option.some.injEq,
      InputIndexedOracle.block] using atIndex
  constructor
  · intro agrees index known
    have present := (Finset.mem_filter.mp known).2
    obtain ⟨entry, member, atEntry⟩ := Finset.mem_biUnion.mp present
    cases entry with
    | start => simp [ObservationReplay.coordinates] at atEntry
    | hash input digest =>
      simp [ObservationReplay.coordinates, CachedOracleResponse.shakeCoordinates] at atEntry
    | output input offset values =>
      obtain ⟨i, bound, position⟩ := Finset.mem_image.mp atEntry
      have shape : (input, offset + i) = (key, index.val) :=
        Sum.inl.inj (by simpa only [CachedOracleResponse.shakeCoordinates, Nat.zero_add] using position)
      obtain ⟨sameKey, sameOffset⟩ := Prod.mk.inj shape
      subst input
      let lane : Fin values.length := ⟨i, Finset.mem_range.mp bound⟩
      have inside : offset + lane.val < count := by
        change offset + i < count
        rw [sameOffset]
        exact index.isLt
      have observed := agrees offset values (List.mem_toFinset.mp member) lane inside
      have actual := (byte offset values (List.mem_toFinset.mp member) lane).trans observed
      change InputIndexedOracle.shake world key (offset + i) = target ⟨offset + i, inside⟩ at actual
      simpa only [InputIndexedOracle.block, Nat.zero_add, sameOffset] using actual
  · intro compatible offset values member i inside
    let index : Fin count := ⟨offset + i.val, inside⟩
    have known : index ∈ knownOffsets history key count := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨Observation.output key offset values, List.mem_toFinset.mpr member, ?_⟩⟩
      exact Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr i.isLt,
        by simp only [CachedOracleResponse.shakeCoordinates, index, Nat.zero_add]⟩
    refine (byte offset values member i).symm.trans ?_
    simpa only [InputIndexedOracle.block, index, Nat.zero_add] using compatible index known

/-- Prefix-only validation of the quoted literal bytes. -/
def ObservedRawQuote (history : List Observation) (early late : Input) : Prop :=
  ∃ (frame : TranscriptFrame.Frame) (size : frame.message.length = 1024),
    NativeIndexQuoteView.response early late = some frame ∧
    ObservedQuoteAgrees history early (fun i : Fin 1024 => frame.message[i.val]'(by rw [size]; exact i.isLt))

set_option maxRecDepth 8192 in
theorem observed_raw_quote_of_truthful (history : List Observation) (world : World) (early late : Input)
    (truthful : ObservationReplay.Agrees world history)
    (quoted : NativeGoldKeySwitchInputRadixQuote.RawQuote world early late) :
    ObservedRawQuote history early late := by
  let frame : TranscriptFrame.Frame := ⟨3, NativeGoldPcsColumns.label, InputIndexedOracle.bytes world early 0 1024⟩
  have size : frame.message.length = 1024 := by
    simpa only [frame] using InputIndexedOracle.bytes_length world early 0 1024
  refine ⟨frame, size, quoted, ?_⟩
  have actual : (fun i : Fin 1024 => frame.message[i.val]'(by rw [size]; exact i.isLt)) =
      InputIndexedOracle.block world early 0 1024 := by
    funext i
    simp only [frame, InputIndexedOracle.bytes, List.getElem_ofFn]
  rw [actual]
  exact (observed_quote_iff_compatible history early world _ truthful).mpr (fun _ _ => rfl)

theorem observed_raw_quote_at_cut {A : Type} {program : Program A} {world : World}
    (cut : NativeGoldKeySwitchInputRadixQuote.Cut program world) :
    ObservedRawQuote (runPrefix cut.first.position program world).run.2 cut.earlier
      (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label NativeFinalColumnOverlap.domain
        NativeFinalColumnOverlap.count) :=
  observed_raw_quote_of_truthful _ world _ _
    ((OracleProgram.prefix_replay cut.first.position program).truthful world) cut.rawQuoted

open scoped Classical in
/-- A raw quote fixed by the current packet pays for every byte coordinate
of the quoted stream that the packet has not yet observed. -/
theorem raw_quote_conditional_exact {A : Type} {past : World → NativeTranscript.Execution A}
    (replay : ObservationReplay.Replayable past) (world : World) (key : Input)
    (count : ℕ) (target : Fin count → InputIndexedOracle.Byte) :
    (law[|{other | (past other).run = (past world).run}])
      {other | InputIndexedOracle.block other key 0 count = target} =
      if ObservedQuoteAgrees (past world).run.2 key target then
        (1 : ENNReal) / 256^(count - (knownOffsets (past world).run.2 key count).card)
      else 0 := by
  classical
  let known := knownOffsets (past world).run.2 key count
  let saved := InputIndexedOracle.block world key 0 count
  have identity : CachedOracleResponse.mask (ObservationReplay.footprint (past world).run.2) world
      (CachedOracleResponse.shakeCoordinates key 0 count) = OracleMaskCounting.mask known saved := by
    funext raw position
    simp [CachedOracleResponse.mask, OracleMaskCounting.mask, known, knownOffsets, saved,
      CachedOracleResponse.shakeCoordinates, InputIndexedOracle.block, InputIndexedOracle.shake]
  have probability := congrArg (fun (measure : Measure (Fin count → InputIndexedOracle.Byte)) =>
    measure ({target} : Set (Fin count → InputIndexedOracle.Byte))) (CachedOracleResponse.shake_response replay world key 0 count)
  rw [Measure.map_apply (InputIndexedOracle.block_measurable _ _ _) (measurableSet_singleton target), identity] at probability
  change (law[|{other | (past other).run = (past world).run}])
    {other | InputIndexedOracle.block other key 0 count = target} = _ at probability
  rw [probability, show ({target} : Set (Fin count → InputIndexedOracle.Byte)) =
    (↑({target} : Finset (Fin count → InputIndexedOracle.Byte)) : Set (Fin count → InputIndexedOracle.Byte)) by simp,
    OracleMaskCounting.targets_probability, Fintype.card_fin]
  have agrees := observed_quote_iff_compatible (past world).run.2 key world target (replay.truthful world)
  by_cases checked : ObservedQuoteAgrees (past world).run.2 key target
  · have compatible := agrees.mp checked
    simp [checked, known, saved, Finset.filter_singleton, compatible]
  · have incompatible : ¬ OracleMaskCounting.compatible known saved target := fun fit => checked (agrees.mpr fit)
    simp [checked, Finset.filter_singleton, incompatible]

/-- A raw quote fixed by the current packet pays for every byte coordinate
of the quoted stream that the packet has not yet observed. -/
theorem raw_quote_conditional {A : Type} {past : World → NativeTranscript.Execution A}
    (replay : ObservationReplay.Replayable past) (world : World) (key : Input)
    (count : ℕ) (target : Fin count → InputIndexedOracle.Byte) :
    (law[|{other | (past other).run = (past world).run}])
      {other | InputIndexedOracle.block other key 0 count = target} ≤
      (1 : ENNReal) / 256^(count - (knownOffsets (past world).run.2 key count).card) := by
  rw [raw_quote_conditional_exact replay world key count target]
  split
  · exact le_rfl
  · exact zero_le

set_option maxRecDepth 8192 in
/-- For fixed candidate index keys the later key determines a single 1024-byte
reply. Each previously unobserved byte costs a factor of 1/256, even with
overlapping or partial reads of the earlier key. -/
theorem index_receipt_quote_conditional {A : Type} {past : World → NativeTranscript.Execution A}
    (replay : ObservationReplay.Replayable past) (world : World) (early late : Input) :
    (law[|{other | (past other).run = (past world).run}])
      {other | NativeGoldKeySwitchInputRadixQuote.RawQuote other early late} ≤
      (1 : ENNReal) / 256^(1024 - (knownOffsets (past world).run.2 early 1024).card) := by
  classical
  cases parsed : NativeIndexQuoteView.response early late with
  | none =>
    simp [NativeGoldKeySwitchInputRadixQuote.RawQuote, parsed]
  | some frame =>
    by_cases size : frame.message.length = 1024
    · let target := fun i : Fin 1024 => frame.message[i.val]'(by rw [size]; exact i.isLt)
      apply (measure_mono (t := {other | InputIndexedOracle.block other early 0 1024 = target}) ?_).trans
        (raw_quote_conditional replay world early 1024 target)
      intro other quote
      change NativeGoldKeySwitchInputRadixQuote.RawQuote other early late at quote
      rw [NativeGoldKeySwitchInputRadixQuote.RawQuote, parsed] at quote
      have message := congrArg TranscriptFrame.Frame.message (Option.some.inj quote)
      change InputIndexedOracle.block other early 0 1024 = target
      funext i
      change (InputIndexedOracle.block other early 0 1024) i = frame.message[i.val]
      have equal := congrArg (fun bytes : Input => bytes[i.val]?) message
      simpa only [InputIndexedOracle.bytes, List.getElem?_ofFn, i.isLt, dite_true,
        List.getElem?_eq_getElem (by rw [size]; exact i.isLt), Option.some.injEq] using equal.symm
    · have impossible (other : World) : ¬ NativeGoldKeySwitchInputRadixQuote.RawQuote other early late := by
        intro quote
        rw [NativeGoldKeySwitchInputRadixQuote.RawQuote, parsed] at quote
        have length := congrArg (fun f : TranscriptFrame.Frame => f.message.length) (Option.some.inj quote)
        exact size (length.trans (InputIndexedOracle.bytes_length _ _ _ _))
      simp [impossible]

theorem raw_quote_seventeen {A : Type} {past : World → NativeTranscript.Execution A}
    (replay : ObservationReplay.Replayable past) (world : World) (key : Input)
    (count : ℕ) (target : Fin count → InputIndexedOracle.Byte)
    (unseen : 17 ≤ count - (knownOffsets (past world).run.2 key count).card) :
    (law[|{other | (past other).run = (past world).run}])
      {other | InputIndexedOracle.block other key 0 count = target} ≤ (1 : ENNReal)/2^136 := by
  apply (raw_quote_conditional replay world key count target).trans
  have lower : (256 : ENNReal)^17 ≤ (256 : ENNReal)^(count - (knownOffsets (past world).run.2 key count).card) :=
    pow_le_pow_right' (by norm_num) unseen
  have convert : (256 : ENNReal)^17 = 2^136 := by norm_num
  rw [convert] at lower
  exact ENNReal.div_le_div_left lower 1

def selectPartialQuote {A : Type} (ancestor : Input → Option Input)
    (packet : (Program A ⊕ A) × List Observation) (minimum : ℕ := 17) :
    Option (Input × (Fin 1024 → InputIndexedOracle.Byte)) := do
  let later ← CausalStreamExposure.firstRead OracleProgramMachine.step packet
  let earlier ← ancestor later
  let response ← NativeIndexQuoteView.response earlier later
  if minimum ≤ 1024 - (knownOffsets packet.2 earlier 1024).card then
    if length : response.message.length = 1024 then
      some (earlier, fun index => response.message[index.val]'(by rw [length]; exact index.isLt))
    else none
  else none

def PartialQuoteEvent {A : Type} (ancestor : Input → Option Input)
    (packet : (Program A ⊕ A) × List Observation) (world : World) : Prop :=
  (selectPartialQuote ancestor packet).elim False (fun (earlier, target) =>
    InputIndexedOracle.block world earlier 0 1024 = target)

def partialQuoteScore {A : Type} (ancestor : Input → Option Input)
    (packet : (Program A ⊕ A) × List Observation) : ENNReal :=
  (selectPartialQuote ancestor packet).elim 0 (fun _ => (1 : ENNReal)/2^136)

theorem selectPartialQuote_unseen {A : Type} (ancestor : Input → Option Input)
    (packet : (Program A ⊕ A) × List Observation) (earlier : Input)
    (target : Fin 1024 → InputIndexedOracle.Byte)
    (minimum : ℕ) (selected : selectPartialQuote ancestor packet minimum = some (earlier, target)) :
    minimum ≤ 1024 - (knownOffsets packet.2 earlier 1024).card := by
  unfold selectPartialQuote at selected
  obtain ⟨later, _, rest⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨key, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨response, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  next unread =>
    split at rest
    · have equal := congrArg Prod.fst (Option.some.inj rest)
      change key = earlier at equal
      exact equal ▸ unread
    · exact False.elim (Bool.false_ne_true (congrArg Option.isSome rest))
  next => exact False.elim (Bool.false_ne_true (congrArg Option.isSome rest))

theorem response_message_le_key (earlier later : Input) (frame : TranscriptFrame.Frame)
    (quoted : NativeIndexQuoteView.response earlier later = some frame) :
    frame.message.length ≤ later.length := by
  unfold NativeIndexQuoteView.response at quoted
  obtain ⟨firstFrames, _, rest⟩ := Option.bind_eq_some_iff.mp quoted
  obtain ⟨laterFrames, parsed, rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · have member := List.mem_of_mem_drop (List.mem_of_head? rest)
    have message_le (frames : List TranscriptFrame.Frame) (found : frame ∈ frames) :
        frame.message.length ≤ (TranscriptFrame.encodeMany frames).length := by
      induction frames with
      | nil => contradiction
      | cons current remaining ih =>
        simp only [TranscriptFrame.encodeMany, List.length_append, TranscriptFrame.encode_length]
        rcases List.mem_cons.mp found with same | later
        · rw [same]
          omega
        · have bound := ih later
          omega
    rw [(TranscriptFrame.decodeAll_sound later laterFrames parsed).2]
    exact message_le laterFrames member
  · exact False.elim (Bool.false_ne_true (congrArg Option.isSome rest))

theorem selectPartialQuote_key_length {A : Type} (ancestor : Input → Option Input)
    (packet : (Program A ⊕ A) × List Observation) (minimum : ℕ) (earlier : Input)
    (target : Fin 1024 → InputIndexedOracle.Byte)
    (selected : selectPartialQuote ancestor packet minimum = some (earlier, target)) :
    ∃ later, CausalStreamExposure.firstRead OracleProgramMachine.step packet = some later ∧ 1024 ≤ later.length := by
  unfold selectPartialQuote at selected
  obtain ⟨later, chosen, rest⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨key, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨response, quoted, rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · split at rest
    next length =>
      exact ⟨later, chosen, length ▸ response_message_le_key key later response quoted⟩
    next => exact False.elim (Bool.false_ne_true (congrArg Option.isSome rest))
  · exact False.elim (Bool.false_ne_true (congrArg Option.isSome rest))

theorem selectPartialQuote_of_raw {A : Type} (ancestor : Input → Option Input)
    (packet : (Program A ⊕ A) × List Observation) (world : World)
    (earlier later label : Input)
    (chosen : CausalStreamExposure.firstRead OracleProgramMachine.step packet = some later)
    (linked : ancestor later = some earlier)
    (quoted : NativeIndexQuoteView.response earlier later =
      some ⟨3, label, InputIndexedOracle.bytes world earlier 0 1024⟩)
    (minimum : ℕ) (unread : minimum ≤ 1024 - (knownOffsets packet.2 earlier 1024).card) :
    selectPartialQuote ancestor packet minimum = some (earlier, InputIndexedOracle.block world earlier 0 1024) := by
  simp only [selectPartialQuote, chosen, Option.bind_eq_bind, Option.bind_some, linked, quoted, unread, ite_true]
  rw [dite_eq_left (InputIndexedOracle.bytes_length world earlier 0 1024)]
  apply congrArg (fun raw => some (earlier, raw))
  funext index
  simp only [InputIndexedOracle.bytes, List.getElem_ofFn]

theorem partial_quote_observed {A : Type} (ancestor : Input → Option Input)
    (packet : (Program A ⊕ A) × List Observation) (world : World)
    (earlier later label : Input)
    (chosen : CausalStreamExposure.firstRead OracleProgramMachine.step packet = some later)
    (linked : ancestor later = some earlier)
    (quoted : NativeIndexQuoteView.response earlier later =
      some ⟨3, label, InputIndexedOracle.bytes world earlier 0 1024⟩)
    (unread : 17 ≤ 1024 - (knownOffsets packet.2 earlier 1024).card) :
    PartialQuoteEvent ancestor packet world := by
  simp only [PartialQuoteEvent, selectPartialQuote_of_raw ancestor packet world earlier later label
    chosen linked quoted 17 unread, Option.elim_some]

theorem cut_partial_quote_or_known {A : Type} (program : Program A) (world : World)
    (ancestor : Input → Option Input) (cut : NativeGoldKeySwitchInputRadixQuote.Cut program world)
    (linked : ancestor (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
      NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) = some cut.earlier) :
    PartialQuoteEvent ancestor (runPrefix cut.first.position program world).run world ∨
      1008 ≤ (knownOffsets (runPrefix cut.first.position program world).run.2 cut.earlier 1024).card := by
  by_cases unread : 17 ≤ 1024 - (knownOffsets (runPrefix cut.first.position program world).run.2 cut.earlier 1024).card
  · exact Or.inl (partial_quote_observed ancestor _ world cut.earlier _ NativeGoldPcsColumns.label
      cut.first.selected linked cut.rawQuoted unread)
  · exact Or.inr (by omega)

theorem partial_quote_lifetime {A : Type} (program : Program A) (ancestor : Input → Option Input) :
    law {world | ∃ position, PartialQuoteEvent ancestor (runPrefix position program world).run world} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^136) ∂law := by
  rw [show {world | ∃ position, PartialQuoteEvent ancestor (runPrefix position program world).run world} =
      ⋃ position, {world | PartialQuoteEvent ancestor (runPrefix position program world).run world} by ext world; simp]
  apply (measure_iUnion_le _).trans
  have each (position : ℕ) : law {world | PartialQuoteEvent ancestor (runPrefix position program world).run world} ≤
      ∫⁻ world, partialQuoteScore ancestor (runPrefix position program world).run ∂law := by
    let replay := OracleProgram.prefix_replay position program
    apply OracleFiberOuterBound.score_bound replay _ (partialQuoteScore ancestor)
    intro world
    rw [NativeShakeProjection.conditional_event_congr replay world
      (fun other => PartialQuoteEvent ancestor (runPrefix position program other).run other)
      (fun other => PartialQuoteEvent ancestor (runPrefix position program world).run other) (by intro other same; rw [same])]
    cases chosen : selectPartialQuote ancestor (runPrefix position program world).run with
    | none => simp [PartialQuoteEvent, partialQuoteScore, chosen]
    | some pair =>
      obtain ⟨earlier, target⟩ := pair
      simpa only [PartialQuoteEvent, partialQuoteScore, chosen, Option.elim_some] using
        raw_quote_seventeen replay world earlier 1024 target (selectPartialQuote_unseen ancestor _ earlier target 17 chosen)
  apply (ENNReal.tsum_le_tsum each).trans
  rw [← lintegral_tsum (fun position =>
    (OracleExecutionLaw.score_measurable (OracleProgram.prefix_replay position program) (partialQuoteScore ancestor)).aemeasurable)]
  apply lintegral_mono
  intro world
  apply ProgramObservationClock.score_sum program world (partialQuoteScore ancestor)
  · intro packet
    unfold partialQuoteScore
    cases selectPartialQuote ancestor packet <;> simp
  · intro packet absent
    simp [partialQuoteScore, selectPartialQuote, CausalStreamExposure.firstRead, absent]

def candidates (ancestor : Input → Option Input) (known : Input) (history : List Observation) :
    List (Option Draw) :=
  history.map fun observation => match observation with
    | .output key _ _ => if ancestor key = some known then NativeIndexQuoteView.draw 5 128 known key else none
    | _ => none

def event {A : Type} (ancestor : Input → Option Input) (packet : (Program A ⊕ A) × List Observation)
    (world : World) : Prop :=
  (CausalStreamExposure.firstRead OracleProgramMachine.step packet).elim False fun key =>
    some (nativeDraw key world) ∈ candidates ancestor key packet.2

theorem uniform_candidates (choices : List (Option Draw)) :
    Pr{let draw ← $ᵗ Draw}[some draw ∈ choices] ≤ (choices.length : ENNReal) * ((1 : ENNReal)/2^640) := by
  classical
  let accepts (i : Fin choices.length) (draw : Draw) := choices.get i = some draw
  have included (draw : Draw) (member : some draw ∈ choices) : ∃ i, accepts i draw := by
    obtain ⟨i, found⟩ := List.mem_iff_get.mp member
    exact ⟨i, found⟩
  have one (i : Fin choices.length) : Pr{let draw ← $ᵗ Draw}[accepts i draw] ≤ (1 : ENNReal)/2^640 := by
    cases choice : choices.get i with
    | none =>
      have empty : ∀ draw : Draw, ¬ accepts i draw := by
        intro draw
        change ¬ choices.get i = some draw
        rw [choice]
        simp
      exact (prEvent_eq_zero_of_forall_not _ _ empty).le.trans zero_le
    | some guess =>
      have same : accepts i = fun draw => draw = guess := by
        funext draw
        apply propext
        change choices.get i = some draw ↔ draw = guess
        rw [choice, Option.some.injEq, eq_comm]
      rw [same, uniform_draw_atom]
  exact (prEvent_mono _ _ _ included).trans (by
    simpa only [Fintype.card_fin] using prEvent_exists_le_card_mul ($ᵗ Draw) accepts one)

theorem conditional {A : Type} (program : Program A) (ancestor : Input → Option Input)
    (position : ℕ) (world : World) :
    let packet := (runPrefix position program world).run
    (law[|{other | (runPrefix position program other).run = packet}])
      {other | event ancestor (runPrefix position program other).run other} ≤
        (packet.2.length : ENNReal) * ((1 : ENNReal)/2^640) := by
  dsimp only
  rw [NativeShakeProjection.conditional_event_congr (OracleProgram.prefix_replay position program) world
    (fun other => event ancestor (runPrefix position program other).run other)
    (fun other => event ancestor (runPrefix position program world).run other)
    (by intro other same; rw [same])]
  cases selected : CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix position program world).run with
  | none => simp only [event, selected, Option.elim_none, Set.ofPred_false, measure_empty, zero_le]
  | some key =>
    simp only [event, selected, Option.elim_some]
    rw [raw_conditional program position world key selected
      (fun draw => some draw ∈ candidates ancestor key (runPrefix position program world).run.2)]
    simpa only [candidates, List.length_map] using
      uniform_candidates (candidates ancestor key (runPrefix position program world).run.2)

private theorem prefix_length_le {A : Type} (program : Program A) (position : ℕ) (world : World) :
    (runPrefix position program world).run.2.length ≤ (run program world).run.2.length := by
  induction position generalizing program with
  | zero => cases program <;> exact Nat.zero_le _
  | succ position ih =>
    cases program with
    | pure => exact Nat.le_refl _
    | start key next => exact Nat.succ_le_succ (ih next)
    | hash key next => exact Nat.succ_le_succ (ih (next (InputIndexedOracle.sha512 world key)))
    | read key offset count next =>
      exact Nat.succ_le_succ (ih (next (InputIndexedOracle.bytes world key offset count)))

private def capped {A : Type} (ancestor : Input → Option Input) (packet : (Program A ⊕ A) × List Observation)
    (world : World) : Prop :=
  packet.2.length ≤ 2^320 ∧ event ancestor packet world

private def score {A : Type} (packet : (Program A ⊕ A) × List Observation) : ENNReal :=
  (CausalStreamExposure.firstRead OracleProgramMachine.step packet).elim 0 (fun _ => 1 / 2^320)

set_option exponentiation.threshold 1024 in
private theorem cap_rate : ((2^320 : ℕ) : ENNReal) * ((1 : ENNReal)/2^640) = (1 : ENNReal)/2^320 := by
  have exactRate : ((2^320 : ℕ) : NNReal) * ((1 : NNReal)/2^640) = (1 : NNReal)/2^320 := by
    apply NNReal.coe_injective
    norm_num
  have cast := congrArg ((↑) : NNReal → ENNReal) exactRate
  simpa only [ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_div (by positivity : (2 : NNReal)^640 ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^320 ≠ 0), ENNReal.coe_one, ENNReal.coe_pow, ENNReal.coe_ofNat] using cast

set_option exponentiation.threshold 1024 in
private theorem double_rate : (1 : ENNReal)/2^320 + 1/2^320 = 1/2^319 := by
  have exactRate : (1 : NNReal)/2^320 + 1/2^320 = 1/2^319 := by
    apply NNReal.coe_injective
    norm_num
  have cast := congrArg ((↑) : NNReal → ENNReal) exactRate
  simpa only [ENNReal.coe_add, ENNReal.coe_div (by positivity : (2 : NNReal)^320 ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^319 ≠ 0), ENNReal.coe_one, ENNReal.coe_pow, ENNReal.coe_ofNat] using cast

private theorem capped_conditional {A : Type} (program : Program A) (ancestor : Input → Option Input)
    (position : ℕ) (world : World) :
    let packet := (runPrefix position program world).run
    (law[|{other | (runPrefix position program other).run = packet}])
      {other | capped ancestor (runPrefix position program other).run other} ≤ score packet := by
  dsimp only
  by_cases short : (runPrefix position program world).run.2.length ≤ 2^320
  · rw [NativeShakeProjection.conditional_event_congr (OracleProgram.prefix_replay position program) world
      (fun other => capped ancestor (runPrefix position program other).run other)
      (fun other => event ancestor (runPrefix position program other).run other) (by
        intro other same
        have length : (runPrefix position program other).run.2.length ≤ 2^320 := by rw [same]; exact short
        simp only [capped, length, true_and])]
    cases selected : CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix position program world).run with
    | none =>
      rw [NativeShakeProjection.conditional_event_congr (OracleProgram.prefix_replay position program) world
        (fun other => event ancestor (runPrefix position program other).run other) (fun _ => False)
        (by intro other same; simp only [event, same, selected, Option.elim_none])]
      simp only [score, selected, Option.elim_none, Set.ofPred_false, measure_empty, le_refl]
    | some key =>
      simp only [score, selected, Option.elim_some]
      exact (conditional program ancestor position world).trans
        ((mul_le_mul' (Nat.cast_le.mpr short) le_rfl).trans_eq cap_rate)
  · rw [NativeShakeProjection.conditional_event_congr (OracleProgram.prefix_replay position program) world
      (fun other => capped ancestor (runPrefix position program other).run other) (fun _ => False)
      (by intro other same; simp only [capped, same, short, false_and])]
    simp only [Set.ofPred_false, measure_empty, zero_le]

private theorem capped_lifetime {A : Type} (program : Program A) (ancestor : Input → Option Input) :
    law {world | ∃ position, capped ancestor (runPrefix position program world).run world} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^320) ∂law := by
  have split : {world | ∃ position, capped ancestor (runPrefix position program world).run world} =
      ⋃ position : ℕ, {world | capped ancestor (runPrefix position program world).run world} := by
    ext world
    simp
  rw [split]
  apply (measure_iUnion_le _).trans
  have each (position : ℕ) : law {world | capped ancestor (runPrefix position program world).run world} ≤
      ∫⁻ world, score (runPrefix position program world).run ∂law :=
    OracleFiberOuterBound.score_bound (OracleProgram.prefix_replay position program) _ score
      (fun world => capped_conditional program ancestor position world)
  apply (ENNReal.tsum_le_tsum each).trans
  rw [← lintegral_tsum (fun position =>
    (OracleExecutionLaw.score_measurable (OracleProgram.prefix_replay position program) score).aemeasurable)]
  apply lintegral_mono
  intro world
  apply ProgramObservationClock.score_sum program world score
  · intro packet
    unfold score
    cases CausalStreamExposure.firstRead OracleProgramMachine.step packet
    · exact zero_le
    · exact le_rfl
  · intro packet absent
    simp only [score, CausalStreamExposure.firstRead, absent, Option.elim_none]

theorem lifetime {A : Type} (program : Program A) (ancestor : Input → Option Input) :
    law {world | ∃ position, event ancestor (runPrefix position program world).run world} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^319) ∂law := by
  let work := fun world => ((run program world).run.2.length : ENNReal)
  have measurable : Measurable work :=
    OracleExecutionLaw.score_measurable (OracleProgram.run_replay program) (fun packet => packet.2.length)
  let short := {world | ∃ position, capped ancestor (runPrefix position program world).run world}
  let long := {world | (2^320 : ENNReal) ≤ work world}
  have included : {world | ∃ position, event ancestor (runPrefix position program world).run world} ⊆ short ∪ long := by
    rintro world ⟨position, matched⟩
    by_cases small : (runPrefix position program world).run.2.length ≤ 2^320
    · exact Or.inl ⟨position, small, matched⟩
    · apply Or.inr
      change (2^320 : ENNReal) ≤ ((run program world).run.2.length : ENNReal)
      have bound : 2^320 ≤ (run program world).run.2.length :=
        (le_of_lt (Nat.lt_of_not_ge small)).trans (prefix_length_le program position world)
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le.mpr bound :
        ((2^320 : ℕ) : ENNReal) ≤ ((run program world).run.2.length : ENNReal))
  have tail : law long ≤ (∫⁻ world, work world ∂law) / 2^320 :=
    meas_ge_le_lintegral_div measurable.aemeasurable (by positivity) (by simp)
  have small := capped_lifetime program ancestor
  change law short ≤ ∫⁻ world, work world * ((1 : ENNReal)/2^320) ∂law at small
  change _ ≤ ∫⁻ world, work world * ((1 : ENNReal)/2^319) ∂law
  refine ((measure_mono included).trans ((measure_union_le _ _).trans (add_le_add small tail))).trans ?_
  have workDiv : (∫⁻ world, work world ∂law) / 2^320 =
      (∫⁻ world, work world ∂law) * ((1 : ENNReal)/2^320) := by
    simp only [div_eq_mul_inv, one_mul]
  rw [lintegral_mul_const _ measurable, lintegral_mul_const _ measurable, workDiv, ← mul_add, double_rate]

set_option exponentiation.threshold 1024 in
/-- A later helper key may be read before the first read of the key whose
receipt it contains. Account for every previously read candidate at that cut,
without an ancestor selector or a fixed pair of keys. -/
theorem backward_raw_index_quote_lifetime {A : Type} (program : Program A) :
    law {world | ∃ early late, ∃ (a : ProgramFirstStreamRead.First program world early)
        (b : ProgramFirstStreamRead.First program world late),
      b.position < a.position ∧ NativeGoldKeySwitchInputRadixQuote.RawQuote world early late} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^319) ∂law := by
  classical
  let test := fun (packet : (Program A ⊕ A) × List Observation) (key : Input) (draw : Draw) =>
    packet.2.length ≤ 2^320 ∧ some draw ∈ candidates (fun _ => some key) key packet.2
  have bound (packet : (Program A ⊕ A) × List Observation) (key : Input) : Pr{let draw ← $ᵗ Draw}[test packet key draw] ≤ (1 : ENNReal)/2^320 := by
    by_cases short : packet.2.length ≤ 2^320
    · simp only [test, short, true_and]
      exact (uniform_candidates _).trans (by
        simp only [candidates, List.length_map]
        exact (mul_le_mul' (Nat.cast_le.mpr short) le_rfl).trans_eq cap_rate)
    · simp only [test, short, false_and, prEvent_false, zero_le]
  let work := fun world => ((run program world).run.2.length : ENNReal)
  have measurable : Measurable work :=
    OracleExecutionLaw.score_measurable (OracleProgram.run_replay program) (fun packet => packet.2.length)
  let short := {world | ∃ position, NativeFinalColumnOverlapLifetime.firstReadPacketTest test
    (runPrefix position program world).run world}
  let long := {world | (2^320 : ENNReal) ≤ work world}
  apply (measure_mono (t := short ∪ long) ?_).trans
  · have small := NativeFinalColumnOverlapLifetime.first_read_packet_test_lifetime program test _ bound
    have tail := meas_ge_le_lintegral_div (μ := law) measurable.aemeasurable
      (by positivity : (2^320 : ENNReal) ≠ 0) (by simp : (2^320 : ENNReal) ≠ ⊤)
    change law short ≤ ∫⁻ world, work world * ((1 : ENNReal)/2^320) ∂law at small
    change law long ≤ (∫⁻ world, work world ∂law) / 2^320 at tail
    apply ((measure_union_le _ _).trans (add_le_add small tail)).trans
    change _ ≤ ∫⁻ world, work world * ((1 : ENNReal)/2^319) ∂law
    rw [lintegral_mul_const _ measurable, lintegral_mul_const _ measurable,
      show (∫⁻ world, work world ∂law) / 2^320 = (∫⁻ world, work world ∂law) * (1 / 2^320) by
        simp only [div_eq_mul_inv, one_mul], ← mul_add, double_rate]
  · rintro world ⟨early, late, a, b, order, raw⟩
    let packet := (runPrefix a.position program world).run
    by_cases size : packet.2.length ≤ 2^320
    · apply Or.inl
      refine ⟨a.position, ?_⟩
      simp only [NativeFinalColumnOverlapLifetime.firstReadPacketTest, a.selected, Option.elim_some]
      refine ⟨size, List.mem_map.mpr ?_⟩
      have observed := b.outputAt
      have prior : packet.2[b.position]? = some (.output late b.offset
          (InputIndexedOracle.bytes world late b.offset b.count)) := by
        unfold packet
        rw [a.history, List.getElem?_take_of_lt order]
        exact observed
      refine ⟨_, List.mem_of_getElem? prior, ?_⟩
      unfold NativeGoldKeySwitchInputRadixQuote.RawQuote at raw
      simp only [NativeIndexQuoteView.draw, raw, Option.bind_eq_bind, Option.bind_some, ↓reduceIte]
      change NativeGoldPcsDraws.typed 5 128 (NativeIndexRequest.ordered (2^5) 128
        (List.ofFn (InputIndexedOracle.block world early 0 (128*8)))) = _
      rw [NativeIndexRequest.ordered_ofFn, NativeIndexFirstReadLaw.typed_ofFn]
      rfl
    · apply Or.inr
      have large := (le_of_lt (Nat.lt_of_not_ge size)).trans (prefix_length_le program a.position world)
      change (2^320 : ENNReal) ≤ ((run program world).run.2.length : ENNReal)
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le.mpr large :
        ((2^320 : ℕ) : ENNReal) ≤ ((run program world).run.2.length : ENNReal))

theorem observed {A : Type} (program : Program A) (world : World) (ancestor : Input → Option Input)
    (cut : NativeGoldKeySwitchInputRadixQuote.Cut program world)
    (known : ProgramFirstStreamRead.First program world cut.earlier)
    (typed : nativeDraw cut.earlier world = cut.firstDraw)
    (selected : ancestor (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
      NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) = some cut.earlier)
    (backward : cut.first.position < known.position) :
    event ancestor (runPrefix known.position program world).run world := by
  let later := NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
    NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count
  have atHistory : ((runPrefix known.position program world).run.2)[cut.first.position]? = some
      (.output later cut.first.offset (InputIndexedOracle.bytes world later cut.first.offset cut.first.count)) := by
    rw [known.history, List.getElem?_take_of_lt backward]
    exact cut.first.outputAt
  simp only [event, known.selected, Option.elim_some, typed, candidates]
  refine List.mem_map.mpr ⟨_, List.mem_of_getElem? atHistory, ?_⟩
  simp only [later, selected, ite_true, cut.quoted]

theorem distinct_reads {A : Type} {program : Program A} {world : World}
    (cut : NativeGoldKeySwitchInputRadixQuote.Cut program world)
    (known : ProgramFirstStreamRead.First program world cut.earlier) :
    known.position ≠ cut.first.position := by
  intro same
  have early := known.outputAt
  rw [same, cut.first.outputAt] at early
  let key : Observation → Input := fun entry => match entry with
    | .output input _ _ => input
    | _ => []
  exact cut.distinct (congrArg key (Option.some.inj early)).symm

theorem native_lifetime {Memory : Type} (ctx : NativeGoldPbsFinalMarker.Context Memory) (memory : Memory) :
    let program := NativeGoldPbsFinalMarker.program ctx memory
    law {world | ∃ (cut : NativeGoldKeySwitchInputRadixQuote.Cut program world)
      (known : ProgramFirstStreamRead.First program world cut.earlier),
      nativeDraw cut.earlier world = cut.firstDraw ∧
      (NativeFirstIndexSelector.selectMarked NativeGoldKeySwitchInputAncestor.marker)
        (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
          NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) = some cut.earlier ∧
      cut.first.position < known.position} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^319) ∂law := by
  dsimp only
  apply le_trans (measure_mono ?_) (lifetime _
    (NativeFirstIndexSelector.selectMarked NativeGoldKeySwitchInputAncestor.marker))
  rintro world ⟨cut, known, typed, chosen, backward⟩
  exact ⟨known.position, observed _ world _ cut known typed chosen backward⟩

end
end FormalProof4FHE.HasteBoots.NativeFinalBackwardQuote
