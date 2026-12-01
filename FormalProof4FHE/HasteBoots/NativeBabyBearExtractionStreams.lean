module
public import FormalProof4FHE.HasteBoots.NativeBabyBearRadixProgram
import all FormalProof4FHE.HasteBoots.NativeBabyBearRadixProgram
import all FormalProof4FHE.HasteBoots.NativeBabyBearLookupLogBudget
import all Init.Data.String.Defs

public section

namespace FormalProof4FHE.HasteBoots.NativeBabyBearRadixProgram
open InputIndexedOracle (Input World)
open NativeTranscript (Transcript)
open NativeFields (BabyBear babyBearModulus)
open NativeBabyBearColumnAuthentication (Row)
open NativeUsizeMessage (Usize)
open OracleProgram (Program run bind)
open NativeBabyBearLookupLogBudget (LookupFactorKeyBudget)
private theorem primeRequest_excludesHeader (header : TranscriptFrame.Frame)
    (label : Input) (count : NativeUsizeMessage.Usize)
    (fits : label.length < TranscriptFrame.lengthLimit) (other : label ≠ header.label)
    (fuel : ℕ) (parent : Transcript) (world : World) (framed : NativeTranscriptFraming.Framed parent) :
    LookupFactorKeyBudget (NativePrimeRequest.request babyBearModulus fuel parent .vector label count) world
      (fun input => (TranscriptFrame.decodeAll input).bind List.getLast? = some header) 0 := by
  refine ⟨∅, by simp, ?_⟩
  intro input offset raw parsed _ observed
  rw [NativePrimeRequest.request_eq_collector] at observed
  rcases NativeFieldObservationScope.request_output_key babyBearModulus fuel (NativePrimeRequest.prepare parent .vector)
    label count world input raw offset observed with same | ⟨consumed, receipt⟩
  · have typed := NativeTranscriptFraming.of_extension framed (NativePrimeIndexExtension.prime_prepare parent .vector)
    obtain ⟨frames, bytes, valid⟩ := typed
    have decoded := TranscriptFrame.decodeAll_encodeMany frames valid
    rw [← bytes] at decoded
    obtain ⟨_, field⟩ := EqualityInputSeparation.field_frames (NativePrimeRequest.prepare parent .vector)
      label babyBearModulus count.val ⟨frames, decoded⟩ fits
    rw [same, field] at parsed
    simp only [Option.bind_some, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.some.injEq] at parsed
    exact (other (congrArg TranscriptFrame.Frame.label parsed)).elim
  · obtain ⟨frames, decoded, _⟩ := Option.bind_eq_some_iff.mp parsed
    exact (NativeTranscript.receipt_not_frame_stream consumed frames
      (receipt.symm.trans (TranscriptFrame.decodeAll_sound input frames decoded).2)).elim

private theorem zeroHeaderBudget_bind {A B : Type} (first : Program A) (next : A → Program B)
    (world : World) (eligible : Input → Prop)
    (before : LookupFactorKeyBudget first world eligible 0)
    (after : LookupFactorKeyBudget (next (run first world).run.1) world eligible 0) :
    LookupFactorKeyBudget (bind first next) world eligible 0 :=
  LookupFactorKeyBudget.bind _ _ _ _ 0 0 before after

open NativeTranscript (utf8 appendBytes) in
private theorem babyBearPackedZeroStart_excludesHeader (shape : InputIndexedOracle.Input)
    (shapeFits : shape.length < TranscriptFrame.lengthLimit) (fuel : ℕ) (parent : Transcript)
    (first : NativePrefixCodec.Vector Row) (count : Usize) (world : World) (header : TranscriptFrame.Frame)
    (equalityLabel : utf8 "packed zero atomic equality v4" ≠ header.label)
    (mixingLabel : utf8 "packed zero atomic first coins v4" ≠ header.label)
    (framed : NativeTranscriptFraming.Framed parent) :
    LookupFactorKeyBudget (babyBearPackedZeroStart shape fuel parent first count) world
      (fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some header) 0 := by
  unfold babyBearPackedZeroStart
  split
  · rename_i valid
    let bound := appendBytes parent (utf8 "packed zerocheck v1") shape
    have boundFramed : NativeTranscriptFraming.Framed bound :=
      NativeTranscriptFraming.absorb parent framed 1 _ _ ⟨by
        change (utf8 "packed zerocheck v1").length < TranscriptFrame.lengthLimit
        decide +kernel, shapeFits⟩
    let label := utf8 "packed zero atomic equality v4"
    have fits : label.length < TranscriptFrame.lengthLimit := by decide +kernel
    apply zeroHeaderBudget_bind _ _ world _
      (primeRequest_excludesHeader header label count fits equalityLabel fuel bound world boundFramed)
    split
    · rename_i points before finished
      have extended := NativePrimeIndexExtension.prime_finished babyBearModulus fuel bound .vector label
        count world fits points before finished
      let encoded := (NativePrefixCodec.vector NativeBabyBearColumnAuthentication.rowCodec).encode first
      let mixing := appendBytes before (utf8 "packed zero first message") encoded
      have mixingFramed : NativeTranscriptFraming.Framed mixing :=
        NativeTranscriptFraming.absorb before (NativeTranscriptFraming.of_extension boundFramed extended)
          1 _ _ ⟨by
            change (utf8 "packed zero first message").length < TranscriptFrame.lengthLimit
            decide +kernel, babyBearExtractionFirst_fits first valid⟩
      apply zeroHeaderBudget_bind _ _ world _
        (primeRequest_excludesHeader header _ 72 (by decide +kernel) mixingLabel fuel mixing world mixingFramed)
      split <;> exact LookupFactorKeyBudget.pure _ world _ 0
    · exact LookupFactorKeyBudget.pure _ world _ 0
  · exact LookupFactorKeyBudget.pure _ world _ 0

open NativeTranscript (utf8) in
private theorem babyBearPackedZeroReduce_excludesHeader (shape : InputIndexedOracle.Input)
    (shapeFits : shape.length < TranscriptFrame.lengthLimit) (fuel : ℕ) (parent : Transcript)
    (first : NativePrefixCodec.Vector Row) (world : World) (header : TranscriptFrame.Frame)
    (equalityLabel : utf8 "packed zero atomic equality v4" ≠ header.label)
    (mixingLabel : utf8 "packed zero atomic first coins v4" ≠ header.label)
    (framed : NativeTranscriptFraming.Framed parent) :
    LookupFactorKeyBudget (babyBearPackedZeroReduce shape fuel parent first) world
      (fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some header) 0 := by
  unfold babyBearPackedZeroReduce
  refine zeroHeaderBudget_bind _ _ world _ ?_ ?_
  · exact babyBearPackedZeroStart_excludesHeader shape shapeFits fuel parent first 56 world header equalityLabel mixingLabel framed
  · exact LookupFactorKeyBudget.pure _ world _ 0

open NativeTranscript (utf8 appendBytes) in
private theorem babyBearTailRounds_excludesHeader (fuel rounds : ℕ) (messages : List Row)
    (expected : Fin 8 → BabyBear) (parent : Transcript) (world : World) (header : TranscriptFrame.Frame)
    (roundLabel : utf8 "packed independent challenges" ≠ header.label)
    (framed : NativeTranscriptFraming.Framed parent)
    (rowFits : ∀ row ∈ messages,
      (NativeBabyBearColumnAuthentication.rowCodec.encode row).length < TranscriptFrame.lengthLimit) :
    LookupFactorKeyBudget (babyBearExtractionTailRounds fuel rounds messages expected parent) world
      (fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some header) 0 := by
  induction rounds generalizing messages expected parent with
  | zero => cases messages <;> exact LookupFactorKeyBudget.pure _ world _ 0
  | succ rounds ih =>
    cases messages with
    | nil => exact LookupFactorKeyBudget.pure _ world _ 0
    | cons row rest =>
      simp only [babyBearExtractionTailRounds]
      split
      · let bound := appendBytes parent (utf8 "packed round") (NativeBabyBearColumnAuthentication.rowCodec.encode row)
        have boundFramed : NativeTranscriptFraming.Framed bound :=
          NativeTranscriptFraming.absorb parent framed 1 _ _ ⟨by
            change (utf8 "packed round").length < TranscriptFrame.lengthLimit
            decide +kernel, rowFits row List.mem_cons_self⟩
        let label := utf8 "packed independent challenges"
        have fits : label.length < TranscriptFrame.lengthLimit := by decide +kernel
        apply zeroHeaderBudget_bind _ _ world _
          (primeRequest_excludesHeader header label 8 fits roundLabel fuel bound world boundFramed)
        split
        · rename_i sampled next finished
          split
          · have extension := NativePrimeIndexExtension.prime_finished babyBearModulus fuel bound .vector label
              8 world fits sampled next finished
            exact zeroHeaderBudget_bind _ _ world _
              (ih rest _ next (NativeTranscriptFraming.of_extension boundFramed extension)
                (fun item member => rowFits item (List.mem_cons_of_mem _ member)))
              (LookupFactorKeyBudget.pure _ world _ 0)
          · exact LookupFactorKeyBudget.pure _ world _ 0
        · exact LookupFactorKeyBudget.pure _ world _ 0
      · exact LookupFactorKeyBudget.pure _ world _ 0

open NativeTranscript (utf8 appendBytes) in
private theorem babyBearPackedZeroTail_excludesHeader (shape : InputIndexedOracle.Input)
    (shapeFits : shape.length < TranscriptFrame.lengthLimit) (fuel : ℕ) (reduced : BabyBearExtractionReduction)
    (messages : NativePrefixCodec.Vector Row) (world : World) (header : TranscriptFrame.Frame)
    (roundLabel : utf8 "packed independent challenges" ≠ header.label)
    (framed : NativeTranscriptFraming.Framed reduced.parent) :
    LookupFactorKeyBudget (babyBearPackedZeroTail shape fuel reduced messages) world
      (fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some header) 0 := by
  unfold babyBearPackedZeroTail
  split
  · rename_i valid
    have rowsFit (row : Row) (member : row ∈ messages.val) :
        (NativeBabyBearColumnAuthentication.rowCodec.encode row).length < TranscriptFrame.lengthLimit := by
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at valid
      have bytes := babyBearRowBytes_le row
      rw [valid.2 row member] at bytes
      exact bytes.trans_lt (by decide)
    let shapeParent := appendBytes reduced.parent (utf8 "packed sumcheck v1") shape
    have shapeFramed : NativeTranscriptFraming.Framed shapeParent :=
      NativeTranscriptFraming.absorb reduced.parent framed 1 _ _ ⟨by
        change (utf8 "packed sumcheck v1").length < TranscriptFrame.lengthLimit
        decide +kernel, shapeFits⟩
    let row := NativeBabyBearLinearRisk.linearRawClaim reduced.claim
    have claimFits : (NativeBabyBearColumnAuthentication.rowCodec.encode row).length < TranscriptFrame.lengthLimit := by
      have bytes := babyBearRowBytes_le row
      rw [show row.val.length = 8 from List.length_ofFn] at bytes
      exact bytes.trans_lt (by decide)
    exact zeroHeaderBudget_bind _ _ world _
      (babyBearTailRounds_excludesHeader fuel 7 messages.val reduced.claim _ world header roundLabel
        (NativeTranscriptFraming.absorb shapeParent shapeFramed 1 _ _ ⟨by
          change (utf8 "packed claimed sum").length < TranscriptFrame.lengthLimit
          decide +kernel, claimFits⟩) rowsFit)
      (LookupFactorKeyBudget.pure _ world _ 0)
  · exact LookupFactorKeyBudget.pure _ world _ 0

open NativeTranscript (utf8) in
/-- Extraction ZeroCheck excludes field headers with labels distinct from its three samplers. -/
private theorem babyBearExtractionZeroCheck_excludesHeader (fuel : ℕ) (parent : Transcript)
    (first messages : NativePrefixCodec.Vector Row) (world : World) (header : TranscriptFrame.Frame)
    (equalityLabel : utf8 "packed zero atomic equality v4" ≠ header.label)
    (mixingLabel : utf8 "packed zero atomic first coins v4" ≠ header.label)
    (roundLabel : utf8 "packed independent challenges" ≠ header.label)
    (framed : NativeTranscriptFraming.Framed parent) :
    LookupFactorKeyBudget (babyBearExtractionZeroCheck fuel parent first messages) world
      (fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some header) 0 := by
  unfold babyBearExtractionZeroCheck
  apply zeroHeaderBudget_bind _ _ world _
    (babyBearPackedZeroReduce_excludesHeader babyBearExtractionShapeBytes (by decide +kernel)
      fuel parent first world header equalityLabel mixingLabel framed)
  cases reached : (run (babyBearExtractionZeroReduce fuel parent first) world).run.1 with
  | none => exact LookupFactorKeyBudget.pure _ world _ 0
  | some reduced =>
    have extension := (babyBearPackedZeroReduce_withoutKeySwitch babyBearExtractionShapeBytes
      fuel parent first world reduced (by decide +kernel) reached).extends
    exact babyBearPackedZeroTail_excludesHeader babyBearExtractionReducedShapeBytes (by decide +kernel)
      fuel reduced messages world header roundLabel (NativeTranscriptFraming.of_extension framed extension)

open NativeTranscript (utf8) in
private theorem singleOpening_excludesHeader (parameters : NativeBabyBearColumnChecks.BatchParameters)
    (fuel : ℕ) (query : NativeBabyBearColumnChecks.RawQuery) (claim : Row)
    (responses : NativeBabyBearSingleOpening.Responses) (parent : Transcript) (root : NativeRootMessage.Digest)
    (columns : List NativeBabyBearColumnAuthentication.Column) (world : World) (header : TranscriptFrame.Frame)
    (kind : header.kind = 4) (singleLabel : NativeBabyBearSingleFieldInput.label ≠ header.label)
    (batchLabel : utf8 "mw batch random linear test" ≠ header.label)
    (framed : NativeTranscriptFraming.Framed parent)
    (fits : (NativeBabyBearSingleOpening.queryBytes root query claim).length < TranscriptFrame.lengthLimit ∧
      (NativeBabyBearSingleOpening.responsesCodec.encode responses).length < TranscriptFrame.lengthLimit) :
    LookupFactorKeyBudget (NativeBabyBearSingleOpening.verifyFromParametersTranscript parameters fuel query
      claim responses parent root columns) world
      (fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some header) 0 := by
  let item : NativeBabyBearSingleOpening.HelperOpening := ⟨root, claim, responses, columns⟩
  have quiet := NativeBabyBearLookupLogBudget.singleOpeningLoop_other_field_key_free header kind singleLabel
    batchLabel parameters fuel query [item] parent world framed (by
      intro packet member
      have same : packet = item := List.mem_singleton.mp member
      subst packet
      exact fits)
  have logs : (run (NativeBabyBearSingleOpening.verifyHelperLoop parameters fuel query [item] parent) world).run.2 =
      (run (NativeBabyBearSingleOpening.verifyFromParametersTranscript parameters fuel query claim responses
        parent root columns) world).run.2 := by
    simp only [NativeBabyBearSingleOpening.verifyHelperLoop, OracleProgram.run_bind, ObservationReplay.run_bind, item]
    split <;> (simp [run]; rfl)
  simpa only [LookupFactorKeyBudget, logs] using quiet

open NativeTranscript (utf8) in
open NativeBlindRotation (Cipher) in
open NativeBabyBearLinearRisk (linearRawQuery linearRawClaim) in
/-- The full extraction verifier excludes field headers disjoint from its samplers and opening. -/
private theorem babyBearExtractionProgram_excludesHeader {dimension : ℕ}
    (zeroFuel openingFuel : ℕ) (parent : Transcript) (positive : 0 < dimension)
    (acc : Cipher babyBearModulus 1024) (output : NativePublic.Ciphertext babyBearModulus dimension)
    (first messages : NativePrefixCodec.Vector Row) (claimed : Fin 8 → BabyBear)
    (parameters : NativeBabyBearColumnChecks.BatchParameters) (root : NativeRootMessage.Digest)
    (responses : NativeBabyBearSingleOpening.Responses)
    (columns : List NativeBabyBearColumnAuthentication.Column) (world : World) (header : TranscriptFrame.Frame)
    (kind : header.kind = 4)
    (equalityLabel : utf8 "packed zero atomic equality v4" ≠ header.label)
    (mixingLabel : utf8 "packed zero atomic first coins v4" ≠ header.label)
    (roundLabel : utf8 "packed independent challenges" ≠ header.label)
    (singleLabel : NativeBabyBearSingleFieldInput.label ≠ header.label)
    (batchLabel : utf8 "mw batch random linear test" ≠ header.label)
    (framed : NativeTranscriptFraming.Framed parent)
    (fits : ∀ claim reached, (run (babyBearExtractionZeroCheck zeroFuel parent first messages) world).run.1 =
      some (claim, reached) →
      (NativeBabyBearSingleOpening.queryBytes root
        (linearRawQuery (claim.query babyBearExtractionNodes) (by decide)) (linearRawClaim claimed)).length <
          TranscriptFrame.lengthLimit ∧
      (NativeBabyBearSingleOpening.responsesCodec.encode responses).length < TranscriptFrame.lengthLimit) :
    LookupFactorKeyBudget (babyBearExtractionProgram zeroFuel openingFuel parent positive acc output first
      messages claimed parameters root responses columns) world
      (fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some header) 0 := by
  unfold babyBearExtractionProgram
  apply zeroHeaderBudget_bind _ _ world _
    (babyBearExtractionZeroCheck_excludesHeader zeroFuel parent first messages world header
      equalityLabel mixingLabel roundLabel framed)
  cases reached : (run (babyBearExtractionZeroCheck zeroFuel parent first messages) world).run.1 with
  | none => exact LookupFactorKeyBudget.pure _ world _ 0
  | some result =>
    obtain ⟨claim, middle⟩ := result
    have extension := (babyBearExtractionZeroCheck_withoutKeySwitch zeroFuel parent world first messages
      claim middle reached).extends
    dsimp only [Option.elim, babyBearExtractionTerminalProgram]
    split
    · exact singleOpening_excludesHeader parameters openingFuel
        (linearRawQuery (claim.query babyBearExtractionNodes) (by decide)) (linearRawClaim claimed)
        responses middle root columns world header kind singleLabel batchLabel
        (NativeTranscriptFraming.of_extension framed extension) (fits claim middle reached)
    · exact LookupFactorKeyBudget.pure _ world _ 0

open NativeBlindRotation (Cipher) in
open NativeBabyBearLinearRisk (linearRawQuery linearRawClaim) in
open NativeTranscript (utf8) in
/-- The extraction program reads no keys from the comparison challenge streams. -/
theorem babyBearExtractionProgram_streamExclusions {dimension : ℕ}
    (zeroFuel openingFuel : ℕ) (parent : Transcript) (positive : 0 < dimension)
    (acc : Cipher babyBearModulus 1024) (output : NativePublic.Ciphertext babyBearModulus dimension)
    (first messages : NativePrefixCodec.Vector Row) (claimed : Fin 8 → BabyBear)
    (parameters : NativeBabyBearColumnChecks.BatchParameters) (root : NativeRootMessage.Digest)
    (responses : NativeBabyBearSingleOpening.Responses)
    (columns : List NativeBabyBearColumnAuthentication.Column) (world : World)
    (framed : NativeTranscriptFraming.Framed parent)
    (fits : ∀ claim reached, (run (babyBearExtractionZeroCheck zeroFuel parent first messages) world).run.1 =
      some (claim, reached) →
      (NativeBabyBearSingleOpening.queryBytes root
        (linearRawQuery (claim.query babyBearExtractionNodes) (by decide)) (linearRawClaim claimed)).length <
          TranscriptFrame.lengthLimit ∧
      (NativeBabyBearSingleOpening.responsesCodec.encode responses).length < TranscriptFrame.lengthLimit) :
    ComparisonStreamKeyExclusions (babyBearExtractionProgram zeroFuel openingFuel parent positive acc output
      first messages claimed parameters root responses columns) world := by
  let program := babyBearExtractionProgram zeroFuel openingFuel parent positive acc output first messages
    claimed parameters root responses columns
  have excluded (header : TranscriptFrame.Frame) (kind : header.kind = 4)
      (eqLabel : utf8 "packed zero atomic equality v4" ≠ header.label)
      (mixLabel : utf8 "packed zero atomic first coins v4" ≠ header.label)
      (roundLabel : utf8 "packed independent challenges" ≠ header.label)
      (singleLabel : NativeBabyBearSingleFieldInput.label ≠ header.label)
      (batchLabel : utf8 "mw batch random linear test" ≠ header.label) :
      LookupFactorKeyBudget program world
        (fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some header) 0 :=
    babyBearExtractionProgram_excludesHeader zeroFuel openingFuel parent positive acc output first messages
      claimed parameters root responses columns world header kind eqLabel mixLabel roundLabel singleLabel
      batchLabel framed fits
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact excluded (EqualityInputSeparation.fieldFrame NativeLookupChallenge.hashLabel babyBearModulus 6)
      rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact excluded (EqualityInputSeparation.fieldFrame NativeLookupChallenge.reciprocalLabel babyBearModulus 6)
      rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro n
    obtain ⟨keys, size, cover⟩ := excluded
      (EqualityInputSeparation.fieldFrame NativeLookupEquality.pointLabel babyBearModulus (n * 6)) rfl
      (by change utf8 "packed zero atomic equality v4" ≠ NativeLookupEquality.pointLabel; decide +kernel)
      (by change utf8 "packed zero atomic first coins v4" ≠ NativeLookupEquality.pointLabel; decide +kernel)
      (by change utf8 "packed independent challenges" ≠ NativeLookupEquality.pointLabel; decide +kernel)
      (by change NativeBabyBearSingleFieldInput.label ≠ NativeLookupEquality.pointLabel; decide +kernel)
      (by change utf8 "mw batch random linear test" ≠ NativeLookupEquality.pointLabel; decide +kernel)
    exact ⟨keys, size, fun key offset raw header => cover key offset raw header.1⟩
  · obtain ⟨keys, size, cover⟩ := excluded NativeBabyBearScalarKey.fieldFrame
      rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    refine ⟨keys, size, ?_⟩
    intro key offset raw parsed
    obtain ⟨view, found⟩ := Option.isSome_iff_exists.mp parsed
    obtain ⟨bytes, valid⟩ := NativeBabyBearScalarKey.parse_sound key view found
    apply cover key offset raw
    rw [bytes, TranscriptFrame.decodeAll_encodeMany _ valid, Option.bind_some]
    simp only [NativeBabyBearScalarKey.View.frames, List.getLast?_append, List.getLast?_cons_cons,
      List.getLast?_singleton, Option.some_or]

private theorem knownInputQuery_excludesHeader (fuel count : ℕ) (parent : Transcript) (world : World)
    (header : TranscriptFrame.Frame) (distinct : babyBearKeySwitchKnownInputChallengeLabel ≠ header.label)
    (framed : NativeTranscriptFraming.Framed parent) :
    LookupFactorKeyBudget (babyBearKeySwitchKnownInputQuery fuel count parent) world
      (fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some header) 0 := by
  induction count generalizing parent with
  | zero => exact LookupFactorKeyBudget.pure _ world _ 0
  | succ count ih =>
    rw [babyBearKeySwitchKnownInputQuery]
    have fits : babyBearKeySwitchKnownInputChallengeLabel.length < TranscriptFrame.lengthLimit := by decide +kernel
    apply zeroHeaderBudget_bind _ _ world _
      (primeRequest_excludesHeader header _ 8 fits distinct fuel parent world framed)
    cases step : (run (NativePrimeRequest.request babyBearModulus fuel parent .vector
        babyBearKeySwitchKnownInputChallengeLabel 8) world).run.1 with
    | suspended _ => exact LookupFactorKeyBudget.pure _ world _ 0
    | finished state next =>
      have extension := NativePrimeIndexExtension.prime_finished babyBearModulus fuel parent .vector
        babyBearKeySwitchKnownInputChallengeLabel 8 world fits state next step
      exact zeroHeaderBudget_bind _ _ world _
        (ih next (NativeTranscriptFraming.of_extension framed extension))
        (LookupFactorKeyBudget.pure _ world _ 0)

open NativeTranscript (utf8) in
open NativeBabyBearLinearRisk (linearRawQuery linearRawClaim) in
private theorem knownInputOpening_excludesHeader (mask : Fin 1024 → BabyBear)
    (parameters : NativeBabyBearColumnChecks.BatchParameters) (fieldFuel openingFuel : ℕ)
    (root : NativeRootMessage.Digest) (opening : BabyBearKeySwitchProductOpening)
    (parent : Transcript) (world : World) (header : TranscriptFrame.Frame) (kind : header.kind = 4)
    (distinct : babyBearKeySwitchKnownInputChallengeLabel ≠ header.label)
    (singleLabel : NativeBabyBearSingleFieldInput.label ≠ header.label)
    (batchLabel : utf8 "mw batch random linear test" ≠ header.label)
    (framed : NativeTranscriptFraming.Framed parent)
    (responsesFit : (NativeBabyBearSingleOpening.responsesCodec.encode opening.responses).length <
      TranscriptFrame.lengthLimit) :
    LookupFactorKeyBudget (babyBearKeySwitchKnownInputOpening mask parameters fieldFuel openingFuel parent root
      opening.responses opening.columns) world
      (fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some header) 0 := by
  unfold babyBearKeySwitchKnownInputOpening
  dsimp only
  apply zeroHeaderBudget_bind _ _ world _ (knownInputQuery_excludesHeader fieldFuel 8 parent world header distinct framed)
  cases reached : (run (babyBearKeySwitchKnownInputQuery fieldFuel 8 parent) world).run.1 with
  | none => exact LookupFactorKeyBudget.pure _ world _ 0
  | some result =>
    obtain ⟨query, middle⟩ := result
    have extension := babyBearKeySwitchKnownInputQuery_extends fieldFuel 8 parent world query middle reached
    let table := SubclaimSourceLayout.source (front := 4) (suffix := 4) (finalMaskMessages mask)
    exact singleOpening_excludesHeader parameters openingFuel
      (linearRawQuery query (by decide)) (linearRawClaim (query.fold table)) opening.responses middle root
      opening.columns world header kind singleLabel batchLabel
      (NativeTranscriptFraming.of_extension framed extension)
      ⟨radixLinearQuery_fits query (by decide) (by decide) root (query.fold table), responsesFit⟩

open NativeTranscript (utf8) in
/-- The public mask opening excludes the four comparison streams on its full execution. -/
theorem babyBearKeySwitchKnownInputOpeningStage_streamExclusions (mask : Fin 1024 → BabyBear)
    (parameters : NativeBabyBearColumnChecks.BatchParameters) (fieldFuel openingFuel : ℕ)
    (root : NativeRootMessage.Digest) (opening : BabyBearKeySwitchProductOpening)
    (parent : Transcript) (world : World)
    (framed : NativeTranscriptFraming.Framed parent)
    (responsesFit : (NativeBabyBearSingleOpening.responsesCodec.encode opening.responses).length <
      TranscriptFrame.lengthLimit) :
    ComparisonStreamKeyExclusions
      ((babyBearKeySwitchKnownInputOpeningStage mask parameters fieldFuel openingFuel root opening).runFrom parent)
      world := by
  have excluded (header : TranscriptFrame.Frame) (kind : header.kind = 4)
      (distinct : babyBearKeySwitchKnownInputChallengeLabel ≠ header.label)
      (singleLabel : NativeBabyBearSingleFieldInput.label ≠ header.label)
      (batchLabel : utf8 "mw batch random linear test" ≠ header.label) :=
    knownInputOpening_excludesHeader mask parameters fieldFuel openingFuel root opening parent world
      header kind distinct singleLabel batchLabel framed responsesFit
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact excluded (EqualityInputSeparation.fieldFrame NativeLookupChallenge.hashLabel babyBearModulus 6)
      rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact excluded (EqualityInputSeparation.fieldFrame NativeLookupChallenge.reciprocalLabel babyBearModulus 6)
      rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro n
    obtain ⟨keys, size, cover⟩ := excluded
      (EqualityInputSeparation.fieldFrame NativeLookupEquality.pointLabel babyBearModulus (n * 6)) rfl
      (by change babyBearKeySwitchKnownInputChallengeLabel ≠ NativeLookupEquality.pointLabel; decide +kernel)
      (by change NativeBabyBearSingleFieldInput.label ≠ NativeLookupEquality.pointLabel; decide +kernel)
      (by change utf8 "mw batch random linear test" ≠ NativeLookupEquality.pointLabel; decide +kernel)
    exact ⟨keys, size, fun key offset raw header => cover key offset raw header.1⟩
  · obtain ⟨keys, size, cover⟩ := excluded NativeBabyBearScalarKey.fieldFrame
      rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    refine ⟨keys, size, ?_⟩
    intro key offset raw parsed
    obtain ⟨view, found⟩ := Option.isSome_iff_exists.mp parsed
    obtain ⟨bytes, valid⟩ := NativeBabyBearScalarKey.parse_sound key view found
    apply cover key offset raw
    rw [bytes, TranscriptFrame.decodeAll_encodeMany _ valid, Option.bind_some]
    simp only [NativeBabyBearScalarKey.View.frames, List.getLast?_append, List.getLast?_cons_cons,
      List.getLast?_singleton, Option.some_or]

open NativeBabyBearLookupRegistry (runVerifierStages) in
/-- Binding and opening the public mask excludes the comparison streams as a verifier block. -/
theorem babyBearKeySwitchKnownInputStages_streamExclusions (mask : Fin 1024 → BabyBear)
    (parameters : NativeBabyBearColumnChecks.BatchParameters) (fieldFuel openingFuel : ℕ)
    (root : NativeRootMessage.Digest) (opening : BabyBearKeySwitchProductOpening)
    (parent : Transcript) (world : World)
    (framed : NativeTranscriptFraming.Framed parent)
    (responsesFit : (NativeBabyBearSingleOpening.responsesCodec.encode opening.responses).length <
      TranscriptFrame.lengthLimit) :
    ComparisonStreamKeyExclusions (runVerifierStages
      [babyBearKeySwitchKnownInputBindingStage parameters root (babyBearKeySwitchKnownInputWords mask),
        babyBearKeySwitchKnownInputOpeningStage mask parameters fieldFuel openingFuel root opening] parent) world := by
  let binding := babyBearKeySwitchKnownInputBindingStage parameters root (babyBearKeySwitchKnownInputWords mask)
  let verify := babyBearKeySwitchKnownInputOpeningStage mask parameters fieldFuel openingFuel root opening
  let next := fun result : Option Transcript => result.elim (.pure none) (runVerifierStages [verify])
  let bound := NativeTranscript.appendBytes parent babyBearKeySwitchKnownInputLabel
    (babyBearKeySwitchKnownInputBytes
      (InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters))
      root (babyBearKeySwitchKnownInputWords mask))
  have reached : (run (binding.runFrom parent) world).run.1 = some bound :=
    babyBearKeySwitchKnownInputBindingStage_result parameters root _ parent world
  have boundFramed : NativeTranscriptFraming.Framed bound :=
    (babyBearKeySwitchKnownInputBindingStage_coverage parameters root _ parent world framed
      (fun context => babyBearKeySwitchKnownInputBytes_fit mask context root)).2.2.1.2 bound reached
  have openingKeys := babyBearKeySwitchKnownInputOpeningStage_streamExclusions mask parameters fieldFuel
    openingFuel root opening bound world boundFramed responsesFit
  have combined (eligible : Input → Prop)
      (quiet : LookupFactorKeyBudget (verify.runFrom bound) world eligible 0) :
      LookupFactorKeyBudget (runVerifierStages [binding, verify] parent) world eligible 0 := by
    change LookupFactorKeyBudget (bind (binding.runFrom parent) next) world eligible 0
    apply zeroHeaderBudget_bind _ _ world _
    · unfold binding babyBearKeySwitchKnownInputBindingStage
      dsimp only
      apply bind_hashSources_budget
      split <;> exact LookupFactorKeyBudget.pure _ world _ 0
    · rw [reached]
      change LookupFactorKeyBudget (runVerifierStages [verify] bound) world eligible 0
      change LookupFactorKeyBudget
        (bind (verify.runFrom bound) fun result : Option Transcript => result.elim (.pure none) (fun t => .pure (some t)))
        world eligible 0
      apply zeroHeaderBudget_bind _ _ world _ quiet
      cases (run (verify.runFrom bound) world).run.1 <;> exact LookupFactorKeyBudget.pure _ world _ 0
  exact ⟨combined _ openingKeys.compression, combined _ openingKeys.reciprocal,
    fun n => combined _ (openingKeys.equality n), combined _ openingKeys.scalar⟩

/-- A calibrated radix linear stage excludes compression, reciprocal, equality and scalar comparison keys. -/
theorem babyBearRadixLinearStage_streamExclusions
    (parameters : NativeBabyBearColumnChecks.BatchParameters) (role : NativeBrakedownCalibration.Role)
    (bits : ℕ) (calibrated : bits = 5 ∨ bits = 8) (positive : 0 < bits)
    (count fieldFuel openingFuel : ℕ) (countFits : count < 2 ^ 64) (countCap : count ≤ 63)
    (root : NativeRootMessage.Digest) (digits borrows : List NativeRootMessage.Digest)
    (values : Fin (2 * NativeBabyBearLinearRisk.canonicalRadixDigitCount bits positive + 2) → Fin 8 → BabyBear)
    (responses : Fin (2 * NativeBabyBearLinearRisk.canonicalRadixDigitCount bits positive + 2) →
      NativeBabyBearSingleOpening.Responses)
    (columns : Fin (2 * NativeBabyBearLinearRisk.canonicalRadixDigitCount bits positive + 2) →
      List NativeBabyBearColumnAuthentication.Column)
    (parent : Transcript) (world : World) (framed : NativeTranscriptFraming.Framed parent)
    (responsesFit : ∀ i, (NativeBabyBearSingleOpening.responsesCodec.encode (responses i)).length <
      TranscriptFrame.lengthLimit) :
    ComparisonStreamKeyExclusions
      ((babyBearRadixLinearStage parameters role bits calibrated positive count fieldFuel openingFuel countFits
        root digits borrows values responses columns).runFrom parent) world :=
  linearPrefix_comparisonStreamKeyExclusions parameters bits calibrated positive count fieldFuel openingFuel
    countFits parent root digits borrows values responses columns world framed
    (fun key _ => radixLinearFramesFit_of_responses count countFits countCap bits positive key _ _
      values responses responsesFit)

open NativeTranscript (utf8) in
private theorem accumulatorSample_excludesHeader (fuel count : ℕ) (parent : Transcript)
    (world : World) (header : TranscriptFrame.Frame)
    (distinct : utf8 "accumulator independent lane challenges" ≠ header.label)
    (framed : NativeTranscriptFraming.Framed parent) :
    LookupFactorKeyBudget (babyBearAccumulatorSample fuel count parent) world
      (fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some header) 0 := by
  induction count generalizing parent with
  | zero => exact LookupFactorKeyBudget.pure _ world _ 0
  | succ count ih =>
    let label := utf8 "accumulator independent lane challenges"
    have fits : label.length < TranscriptFrame.lengthLimit := by decide +kernel
    simp only [babyBearAccumulatorSample]
    apply zeroHeaderBudget_bind _ _ world _
      (primeRequest_excludesHeader header label 8 fits distinct fuel parent world framed)
    split
    · exact LookupFactorKeyBudget.pure _ world _ 0
    · rename_i sampled next finished
      have extension := NativePrimeIndexExtension.prime_finished babyBearModulus fuel parent .vector
        label 8 world fits sampled next finished
      exact zeroHeaderBudget_bind _ _ world _
        (ih next (NativeTranscriptFraming.of_extension framed extension))
        (LookupFactorKeyBudget.pure _ world _ 0)

open NativeBabyBearLookupRegistry (VerifierStage runVerifierStages) in
private theorem runStages_zeroStreamBudget (stages : List VerifierStage) (parent : Transcript) (world : World)
    (eligible : Input → Prop) (framed : NativeTranscriptFraming.Framed parent)
    (covered : ∀ stage ∈ stages, ∀ input, NativeTranscriptFraming.Framed input →
      LookupFactorKeyBudget (stage.runFrom input) world eligible 0 ∧
      ∀ next, (run (stage.runFrom input) world).run.1 = some next → NativeTranscriptFraming.Framed next) :
    LookupFactorKeyBudget (runVerifierStages stages parent) world eligible 0 := by
  induction stages generalizing parent with
  | nil => exact LookupFactorKeyBudget.pure _ world _ 0
  | cons stage rest ih =>
    rw [runVerifierStages]
    obtain ⟨quiet, preserves⟩ := covered stage List.mem_cons_self parent framed
    apply zeroHeaderBudget_bind _ _ world _ quiet
    cases reached : (run (stage.runFrom parent) world).run.1 with
    | none => exact LookupFactorKeyBudget.pure _ world _ 0
    | some next =>
      exact ih next (preserves next reached) (fun other member => covered other (List.mem_cons_of_mem _ member))

open NativeTranscript (utf8) in
open NativeBabyBearLookupRegistry (hashSources) in
private theorem accumulatorStage_excludesHeader
    {sources : AccumulatorMatrixSoundness.Sources BabyBear 8 7 10}
    (call : BabyBearAccumulatorCall sources) (checked : call.Checked)
    (fieldFuel openingFuel : ℕ) (parent : Transcript) (world : World) (header : TranscriptFrame.Frame)
    (kind : header.kind = 4)
    (distinct : utf8 "accumulator independent lane challenges" ≠ header.label)
    (single : NativeBabyBearSingleFieldInput.label ≠ header.label)
    (batch : utf8 "mw batch random linear test" ≠ header.label)
    (framed : NativeTranscriptFraming.Framed parent) :
    LookupFactorKeyBudget ((call.stage fieldFuel openingFuel).runFrom parent) world
      (fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some header) 0 := by
  unfold BabyBearAccumulatorCall.stage babyBearBoundAccumulatorProgram
  dsimp only
  apply zeroHeaderBudget_bind _ _ world _
  · unfold babyBearAccumulatorBindingProgram
    apply bind_hashSources_budget
    split <;> exact LookupFactorKeyBudget.pure _ world _ 0
  · cases reached : (run (babyBearAccumulatorBindingProgram parent sources call.parameters call.roots) world).run.1 with
    | none => exact LookupFactorKeyBudget.pure _ world _ 0
    | some bound =>
      obtain ⟨boundEq, frameFits⟩ :=
        babyBearAccumulatorBindingProgram_origin parent bound world sources call.parameters call.roots reached
      have boundFramed := (babyBearAccumulatorBinding_framed parent bound _ boundEq framed frameFits).1
      dsimp only [Option.elim, babyBearSampledAccumulatorProgram, babyBearAccumulatorProgram]
      apply zeroHeaderBudget_bind _ _ world _
        (accumulatorSample_excludesHeader fieldFuel (1 + 10 + 7) bound world header distinct boundFramed)
      cases sampled : (run (babyBearAccumulatorSample fieldFuel (1 + 10 + 7) bound) world).run.1 with
      | none => exact LookupFactorKeyBudget.pure _ world _ 0
      | some result =>
        obtain ⟨query, middle⟩ := result
        have extension := (babyBearAccumulatorSample_withoutKeySwitch fieldFuel (1 + 10 + 7)
          bound world query middle sampled).extends
        let parts := AccumulatorQuerySplit.parts (c := 7) (r := 10) query
        dsimp only [Option.elim, babyBearAccumulatorTerminal]
        split
        · apply runStages_zeroStreamBudget _ _ _ _ (NativeTranscriptFraming.of_extension boundFramed extension)
          intro stage member input inputFramed
          obtain ⟨slot, rfl⟩ := List.mem_ofFn.mp member
          let item := BabyBearAccumulatorBatch.ofCompression parts.1 parts.2.1 parts.2.2 sources.finish
            slot (call.parameters slot) (call.roots slot) (call.claims query slot) (call.responses slot) (call.columns slot)
          have quiet := NativeBabyBearLookupLogBudget.opening_source_opening_key_free ⟨header, kind, single, batch⟩
            item.parameters openingFuel item.queries item.claims item.responses input item.root item.columns world
            inputFramed (checked.fits query slot) (checked.responseFits slot)
          have coverage := item.coverage openingFuel .source input world inputFramed
            (checked.calibrated slot).built (checked.fits query slot) (checked.responseFits slot)
          exact ⟨quiet, fun next accepted => (coverage.2.2.2 next accepted).1⟩
        · exact LookupFactorKeyBudget.pure _ world _ 0

/-- The checked accumulator excludes all comparison challenge keys on every execution. -/
theorem BabyBearAccumulatorCall.streamExclusions
    {sources : AccumulatorMatrixSoundness.Sources BabyBear 8 7 10}
    (call : BabyBearAccumulatorCall sources) (checked : call.Checked)
    (fieldFuel openingFuel : ℕ) (parent : Transcript) (world : World)
    (framed : NativeTranscriptFraming.Framed parent) :
    ComparisonStreamKeyExclusions ((call.stage fieldFuel openingFuel).runFrom parent) world := by
  have excluded (header : TranscriptFrame.Frame) (kind : header.kind = 4)
      (distinct : NativeTranscript.utf8 "accumulator independent lane challenges" ≠ header.label)
      (single : NativeBabyBearSingleFieldInput.label ≠ header.label)
      (batch : NativeTranscript.utf8 "mw batch random linear test" ≠ header.label) :=
    accumulatorStage_excludesHeader call checked fieldFuel openingFuel parent world header kind distinct
      single batch framed
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact excluded (EqualityInputSeparation.fieldFrame NativeLookupChallenge.hashLabel babyBearModulus 6)
      rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact excluded (EqualityInputSeparation.fieldFrame NativeLookupChallenge.reciprocalLabel babyBearModulus 6)
      rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro n
    obtain ⟨keys, size, cover⟩ := excluded
      (EqualityInputSeparation.fieldFrame NativeLookupEquality.pointLabel babyBearModulus (n * 6)) rfl
      (by change NativeTranscript.utf8 "accumulator independent lane challenges" ≠ NativeLookupEquality.pointLabel; decide +kernel)
      (by change NativeBabyBearSingleFieldInput.label ≠ NativeLookupEquality.pointLabel; decide +kernel)
      (by change NativeTranscript.utf8 "mw batch random linear test" ≠ NativeLookupEquality.pointLabel; decide +kernel)
    exact ⟨keys, size, fun key offset raw header => cover key offset raw header.1⟩
  · obtain ⟨keys, size, cover⟩ := excluded NativeBabyBearScalarKey.fieldFrame
      rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    refine ⟨keys, size, ?_⟩
    intro key offset raw parsed
    obtain ⟨view, found⟩ := Option.isSome_iff_exists.mp parsed
    obtain ⟨bytes, valid⟩ := NativeBabyBearScalarKey.parse_sound key view found
    apply cover key offset raw
    rw [bytes, TranscriptFrame.decodeAll_encodeMany _ valid, Option.bind_some]
    simp only [NativeBabyBearScalarKey.View.frames, List.getLast?_append, List.getLast?_cons_cons,
      List.getLast?_singleton, Option.some_or]

open NativeTranscript (utf8) in
private theorem nttCompression_excludesHeader (fuel count : ℕ) (parent : Transcript)
    (world : World) (header : TranscriptFrame.Frame)
    (distinct : utf8 "packed NTT coefficient compression" ≠ header.label)
    (framed : NativeTranscriptFraming.Framed parent) :
    LookupFactorKeyBudget (babyBearNttCompressionProgram fuel count parent) world
      (fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some header) 0 := by
  induction count generalizing parent with
  | zero => exact LookupFactorKeyBudget.pure _ world _ 0
  | succ count ih =>
    let label := utf8 "packed NTT coefficient compression"
    have fits : label.length < TranscriptFrame.lengthLimit := by decide +kernel
    rw [babyBearNttCompressionProgram]
    apply zeroHeaderBudget_bind _ _ world _
      (primeRequest_excludesHeader header label 8 fits distinct fuel parent world framed)
    split
    · exact LookupFactorKeyBudget.pure _ world _ 0
    · rename_i sampled next finished
      have extension := NativePrimeIndexExtension.prime_finished babyBearModulus fuel parent .vector
        label 8 world fits sampled next finished
      exact zeroHeaderBudget_bind _ _ world _
        (ih next (NativeTranscriptFraming.of_extension framed extension)) (LookupFactorKeyBudget.pure _ world _ 0)

open NativeBabyBearColumnChecks (BatchQueries BatchClaims batchResponsesCodec) in
open NativeBabyBearLookupLogBudget (OpeningFieldHeader) in
private theorem nttBatchPair_excludesHeader (fuel : ℕ) (queries : BatchQueries)
    (claims : Bool → BatchClaims) (openings : Bool → BabyBearNttBatchOpening)
    (parent : Transcript) (world : World) (scope : OpeningFieldHeader)
    (framed : NativeTranscriptFraming.Framed parent)
    (fits : ∀ side context, (NativeBabyBearBatchRoot.frame context (openings side).root queries
      (claims side)).message.length < TranscriptFrame.lengthLimit)
    (responseFits : ∀ side, (batchResponsesCodec.encode (openings side).responses).length < TranscriptFrame.lengthLimit) :
    let verify := fun side input => NativeBabyBearBatchTranscript.verifyFromParametersTranscript
      (openings side).parameters fuel queries (claims side) (openings side).responses input
      (openings side).root (openings side).columns
    LookupFactorKeyBudget (bind (verify false parent) fun result =>
      result.elim (.pure none) (verify true)) world
      (fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some scope.frame) 0 := by
  intro verify
  have covered (side : Bool) (input : Transcript) (valid : NativeTranscriptFraming.Framed input) :
      LookupFactorKeyBudget (verify side input) world
        (fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some scope.frame) 0 :=
    NativeBabyBearLookupLogBudget.opening_source_opening_key_free scope _ fuel queries (claims side) _
      input _ _ world valid (fits side) (responseFits side)
  apply zeroHeaderBudget_bind _ _ world _ (covered false parent framed)
  cases reached : (run (verify false parent) world).run.1 with
  | none => exact LookupFactorKeyBudget.pure _ world _ 0
  | some next =>
    have ext := NativeBabyBearBatchTranscript.verifyFromParametersTranscript_extends
      (openings false).parameters fuel queries (claims false) (openings false).responses parent
      (openings false).root (openings false).columns world next (fits false) (responseFits false) reached
    exact covered true next (NativeTranscriptFraming.of_extension framed ext)

open NativeTranscript (utf8) in
open NativeBabyBearLookupLogBudget (OpeningFieldHeader) in
private theorem nttExclusions_of_headers {A : Type} (program : Program A) (world : World)
    (excluded : ∀ scope : OpeningFieldHeader,
      utf8 "packed NTT atomic row points v2" ≠ scope.frame.label →
      utf8 "packed NTT coefficient compression" ≠ scope.frame.label →
      LookupFactorKeyBudget program world
        (fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some scope.frame) 0) :
    ComparisonStreamKeyExclusions program world := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact excluded ⟨EqualityInputSeparation.fieldFrame NativeLookupChallenge.hashLabel babyBearModulus 6,
      rfl, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  · exact excluded ⟨EqualityInputSeparation.fieldFrame NativeLookupChallenge.reciprocalLabel babyBearModulus 6,
      rfl, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  · intro n
    obtain ⟨keys, size, cover⟩ := excluded
      ⟨EqualityInputSeparation.fieldFrame NativeLookupEquality.pointLabel babyBearModulus (n * 6), rfl,
        by change NativeBabyBearSingleFieldInput.label ≠ NativeLookupEquality.pointLabel; decide +kernel,
        by change utf8 "mw batch random linear test" ≠ NativeLookupEquality.pointLabel; decide +kernel⟩
      (by change utf8 "packed NTT atomic row points v2" ≠ NativeLookupEquality.pointLabel; decide +kernel)
      (by change utf8 "packed NTT coefficient compression" ≠ NativeLookupEquality.pointLabel; decide +kernel)
    exact ⟨keys, size, fun key offset raw header => cover key offset raw header.1⟩
  · obtain ⟨keys, size, cover⟩ := excluded ⟨NativeBabyBearScalarKey.fieldFrame,
      rfl, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
    refine ⟨keys, size, ?_⟩
    intro key offset raw parsed
    obtain ⟨view, found⟩ := Option.isSome_iff_exists.mp parsed
    obtain ⟨bytes, valid⟩ := NativeBabyBearScalarKey.parse_sound key view found
    apply cover key offset raw
    rw [bytes, TranscriptFrame.decodeAll_encodeMany _ valid, Option.bind_some]
    simp only [NativeBabyBearScalarKey.View.frames, List.getLast?_append, List.getLast?_cons_cons,
      List.getLast?_singleton, Option.some_or]

private theorem blindNttPrepare_excludesHeader (fuel : ℕ) (parent : Transcript) (world : World) (header : TranscriptFrame.Frame)
    (rowLabel : NativeTranscript.utf8 "packed NTT atomic row points v2" ≠ header.label)
    (compressionLabel : NativeTranscript.utf8 "packed NTT coefficient compression" ≠ header.label)
    (transform : (NTTCompression.Position 7 8 → BabyBear) →ₗ[BabyBear] (NTTCompression.Position 7 8 → BabyBear))
    (rows : BabyBearNttFoldedTable × BabyBearNttFoldedTable)
    (framed : NativeTranscriptFraming.Framed parent) (foldedFits : TranscriptFrame.Valid (babyBearNttFoldedFrame rows)) :
    LookupFactorKeyBudget (babyBearBlindRotationNttPrepareRowsProgram fuel parent transform rows) world
      (fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some header) 0 := by
  let label := NativeTranscript.utf8 "packed NTT atomic row points v2"
  have fits : label.length < TranscriptFrame.lengthLimit := by
    change (NativeTranscript.utf8 "packed NTT atomic row points v2").length < _
    decide +kernel
  unfold babyBearBlindRotationNttPrepareRowsProgram
  split
  · apply zeroHeaderBudget_bind _ _ world _ (primeRequest_excludesHeader header label 88 fits rowLabel fuel parent world framed)
    split
    · exact LookupFactorKeyBudget.pure _ world _ 0
    · rename_i sampled next finished
      have extension := NativePrimeIndexExtension.prime_finished babyBearModulus fuel parent .vector label
        88 world fits sampled next finished
      have folded := NativeTranscriptFraming.absorb next (NativeTranscriptFraming.of_extension framed extension)
        1 (babyBearNttFoldedFrame rows).label (babyBearNttFoldedFrame rows).message foldedFits
      split
      · exact LookupFactorKeyBudget.pure _ world _ 0
      · split
        · exact zeroHeaderBudget_bind _ _ world _ (nttCompression_excludesHeader fuel 7 _ world header compressionLabel folded)
            (LookupFactorKeyBudget.pure _ world _ 0)
        · exact LookupFactorKeyBudget.pure _ world _ 0
  · exact LookupFactorKeyBudget.pure _ world _ 0

private theorem keyNttPrepare_excludesHeader (fuel : ℕ) (parent : Transcript) (world : World) (header : TranscriptFrame.Frame)
    (rowLabel : NativeTranscript.utf8 "packed NTT atomic row points v2" ≠ header.label)
    (compressionLabel : NativeTranscript.utf8 "packed NTT coefficient compression" ≠ header.label)
    (transform : (NTTCompression.Position 7 8 → BabyBear) →ₗ[BabyBear] (NTTCompression.Position 7 8 → BabyBear))
    (rows : BabyBearNttFoldedTable × BabyBearNttFoldedTable)
    (framed : NativeTranscriptFraming.Framed parent) (foldedFits : TranscriptFrame.Valid (babyBearNttFoldedFrame rows)) :
    LookupFactorKeyBudget (babyBearNttPrepareRowsProgram fuel parent transform rows) world
      (fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some header) 0 := by
  let label := NativeTranscript.utf8 "packed NTT atomic row points v2"
  have fits : label.length < TranscriptFrame.lengthLimit := by
    change (NativeTranscript.utf8 "packed NTT atomic row points v2").length < _
    decide +kernel
  unfold babyBearNttPrepareRowsProgram
  split
  · apply zeroHeaderBudget_bind _ _ world _ (primeRequest_excludesHeader header label 8 fits rowLabel fuel parent world framed)
    split
    · exact LookupFactorKeyBudget.pure _ world _ 0
    · rename_i sampled next finished
      have extension := NativePrimeIndexExtension.prime_finished babyBearModulus fuel parent .vector label
        8 world fits sampled next finished
      have folded := NativeTranscriptFraming.absorb next (NativeTranscriptFraming.of_extension framed extension)
        1 (babyBearNttFoldedFrame rows).label (babyBearNttFoldedFrame rows).message foldedFits
      split
      · exact LookupFactorKeyBudget.pure _ world _ 0
      · split
        · exact zeroHeaderBudget_bind _ _ world _ (nttCompression_excludesHeader fuel 7 _ world header compressionLabel folded)
            (LookupFactorKeyBudget.pure _ world _ 0)
        · exact LookupFactorKeyBudget.pure _ world _ 0
  · exact LookupFactorKeyBudget.pure _ world _ 0

open NativeBabyBearLookupLogBudget (OpeningFieldHeader LookupFactorKeyBudget.hash) in
/-- The checked blind rotation NTT call excludes every comparison stream. -/
theorem BabyBearBlindRotationNttCall.streamExclusions (call : BabyBearBlindRotationNttCall) (checked : call.Checked)
    (fieldFuel openingFuel : ℕ) (parent : Transcript) (world : World)
    (framed : NativeTranscriptFraming.Framed parent) :
    ComparisonStreamKeyExclusions (babyBearBlindRotationNttProgram fieldFuel openingFuel parent call.rows call.openings) world := by
  apply nttExclusions_of_headers
  intro scope rowLabel compressionLabel
  obtain ⟨_, foldedFits, fits, responseFits⟩ := checked
  dsimp only [babyBearBlindRotationNttProgram]
  split
  · apply LookupFactorKeyBudget.hash _ _ _ world
    apply LookupFactorKeyBudget.hash _ _ _ world
    let bound := bindBabyBearNtt parent 1024 8 2048
      (NativeFieldRepresentation.babyOfValue NativeNTTRoots.babyBearMain) (fun side =>
        if side then (InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput (call.openings true).parameters),
          (call.openings true).root)
        else (InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput (call.openings false).parameters),
          (call.openings false).root))
    have valid : NativeTranscriptFraming.Framed bound := by
      unfold bound bindBabyBearNtt
      exact NativeTranscriptFraming.absorb parent framed 1 NativeRootInputView.nttLabel _
        ⟨by change NativeRootInputView.nttLabel.length < _; decide +kernel, babyBearNttBinding_fits _ _ _ _ _⟩
    change LookupFactorKeyBudget (babyBearBlindRotationNttProgramFromBinding fieldFuel openingFuel bound babyBearKeySwitchNttTransform
      call.rows (call.openings false) (call.openings true)) world _ 0
    unfold babyBearBlindRotationNttProgramFromBinding
    apply zeroHeaderBudget_bind _ _ world _
      (blindNttPrepare_excludesHeader fieldFuel bound world scope.frame rowLabel compressionLabel _ _
        valid foldedFits)
    cases reached : (run (babyBearBlindRotationNttPrepareRowsProgram fieldFuel bound babyBearKeySwitchNttTransform call.rows) world).run.1 with
    | none => exact LookupFactorKeyBudget.pure _ world _ 0
    | some prepared =>
      have extension := babyBearBlindRotationNttPrepareRowsProgram_extends fieldFuel bound world
        babyBearKeySwitchNttTransform call.rows prepared foldedFits reached
      change LookupFactorKeyBudget (babyBearBlindRotationNttTerminalProgram openingFuel prepared
        (call.openings false) (call.openings true)) world _ 0
      exact nttBatchPair_excludesHeader openingFuel prepared.batchQueries prepared.batchClaims call.openings
        prepared.compression.next world scope (NativeTranscriptFraming.of_extension valid extension)
        (fits prepared) responseFits
  · exact LookupFactorKeyBudget.pure _ world _ 0

open NativeBabyBearLookupLogBudget (OpeningFieldHeader LookupFactorKeyBudget.hash) in
/-- The checked key switch NTT call excludes every comparison stream. -/
theorem BabyBearKeySwitchNttCall.streamExclusions (call : BabyBearKeySwitchNttCall) (checked : call.Checked)
    (fieldFuel openingFuel : ℕ) (parent : Transcript) (world : World)
    (framed : NativeTranscriptFraming.Framed parent) :
    ComparisonStreamKeyExclusions (babyBearKeySwitchNttProgram fieldFuel openingFuel parent call.rows call.openings) world := by
  apply nttExclusions_of_headers
  intro scope rowLabel compressionLabel
  obtain ⟨_, foldedFits, fits, responseFits⟩ := checked
  dsimp only [babyBearKeySwitchNttProgram]
  split
  · apply LookupFactorKeyBudget.hash _ _ _ world
    apply LookupFactorKeyBudget.hash _ _ _ world
    let bound := bindBabyBearNtt parent 1024 8 2
      (NativeFieldRepresentation.babyOfValue NativeNTTRoots.babyBearMain) (fun side =>
        if side then (InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput (call.openings true).parameters),
          (call.openings true).root)
        else (InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput (call.openings false).parameters),
          (call.openings false).root))
    have valid : NativeTranscriptFraming.Framed bound := by
      unfold bound bindBabyBearNtt
      exact NativeTranscriptFraming.absorb parent framed 1 NativeRootInputView.nttLabel _
        ⟨by change NativeRootInputView.nttLabel.length < _; decide +kernel, babyBearNttBinding_fits _ _ _ _ _⟩
    change LookupFactorKeyBudget (babyBearNttProgram fieldFuel openingFuel bound babyBearKeySwitchNttTransform
      call.rows (call.openings false) (call.openings true)) world _ 0
    unfold babyBearNttProgram
    apply zeroHeaderBudget_bind _ _ world _
      (keyNttPrepare_excludesHeader fieldFuel bound world scope.frame rowLabel compressionLabel _ _
        valid foldedFits)
    cases reached : (run (babyBearNttPrepareRowsProgram fieldFuel bound babyBearKeySwitchNttTransform call.rows) world).run.1 with
    | none => exact LookupFactorKeyBudget.pure _ world _ 0
    | some prepared =>
      have extension := babyBearNttPrepareRowsProgram_extends fieldFuel bound world
        babyBearKeySwitchNttTransform call.rows prepared foldedFits reached
      change LookupFactorKeyBudget (babyBearNttTerminalProgram openingFuel prepared
        (call.openings false) (call.openings true)) world _ 0
      exact nttBatchPair_excludesHeader openingFuel prepared.batchQueries prepared.batchClaims call.openings
        prepared.compression.next world scope (NativeTranscriptFraming.of_extension valid extension)
        (fits prepared) responseFits
  · exact LookupFactorKeyBudget.pure _ world _ 0


/-- Sequence the checked NTT calls with zero comparison keys, including early rejection. -/
theorem runBabyBearBlindRotationNttCalls_streamExclusions
    (fieldFuel openingFuel : ℕ) (calls : List BabyBearBlindRotationNttCall) (parent : Transcript) (world : World)
    (checked : ∀ call ∈ calls, BabyBearBlindRotationNttCall.Checked call)
    (framed : NativeTranscriptFraming.Framed parent) :
    ComparisonStreamKeyExclusions (runBabyBearBlindRotationNttCalls fieldFuel openingFuel calls parent) world := by
  induction calls generalizing parent with
  | nil =>
    exact ⟨LookupFactorKeyBudget.pure _ _ _ _, LookupFactorKeyBudget.pure _ _ _ _,
      fun _ => LookupFactorKeyBudget.pure _ _ _ _, LookupFactorKeyBudget.pure _ _ _ _⟩
  | cons call rest ih =>
    let first := babyBearBlindRotationNttProgram fieldFuel openingFuel parent call.rows call.openings
    have callChecked := checked call List.mem_cons_self
    have early := call.streamExclusions callChecked fieldFuel openingFuel parent world framed
    let next := fun result : Option Transcript => result.elim (.pure none)
      (runBabyBearBlindRotationNttCalls fieldFuel openingFuel rest)
    have late : ComparisonStreamKeyExclusions (next (run first world).run.1) world := by
      cases reached : (run first world).run.1 with
      | none =>
        exact ⟨LookupFactorKeyBudget.pure _ _ _ _, LookupFactorKeyBudget.pure _ _ _ _,
          fun _ => LookupFactorKeyBudget.pure _ _ _ _, LookupFactorKeyBudget.pure _ _ _ _⟩
      | some middle =>
        have extension := babyBearBlindRotationNttProgram_extends fieldFuel openingFuel parent world call.rows call.openings
          middle reached callChecked.2.1 callChecked.2.2.1 callChecked.2.2.2
        exact ih middle (fun other member => checked other (List.mem_cons_of_mem _ member))
          (NativeTranscriptFraming.of_extension framed extension)
    exact ⟨zeroHeaderBudget_bind _ _ _ _ early.compression late.compression,
      zeroHeaderBudget_bind _ _ _ _ early.reciprocal late.reciprocal,
      fun n => zeroHeaderBudget_bind _ _ _ _ (early.equality n) (late.equality n),
      zeroHeaderBudget_bind _ _ _ _ early.scalar late.scalar⟩

/-- Sequence the checked NTT calls with zero comparison keys, including early rejection. -/
theorem runBabyBearKeySwitchNttCalls_streamExclusions
    (fieldFuel openingFuel : ℕ) (calls : List BabyBearKeySwitchNttCall) (parent : Transcript) (world : World)
    (checked : ∀ call ∈ calls, BabyBearKeySwitchNttCall.Checked call)
    (framed : NativeTranscriptFraming.Framed parent) :
    ComparisonStreamKeyExclusions (runBabyBearKeySwitchNttCalls fieldFuel openingFuel calls parent) world := by
  induction calls generalizing parent with
  | nil =>
    exact ⟨LookupFactorKeyBudget.pure _ _ _ _, LookupFactorKeyBudget.pure _ _ _ _,
      fun _ => LookupFactorKeyBudget.pure _ _ _ _, LookupFactorKeyBudget.pure _ _ _ _⟩
  | cons call rest ih =>
    let first := babyBearKeySwitchNttProgram fieldFuel openingFuel parent call.rows call.openings
    have callChecked := checked call List.mem_cons_self
    have early := call.streamExclusions callChecked fieldFuel openingFuel parent world framed
    let next := fun result : Option Transcript => result.elim (.pure none)
      (runBabyBearKeySwitchNttCalls fieldFuel openingFuel rest)
    have late : ComparisonStreamKeyExclusions (next (run first world).run.1) world := by
      cases reached : (run first world).run.1 with
      | none =>
        exact ⟨LookupFactorKeyBudget.pure _ _ _ _, LookupFactorKeyBudget.pure _ _ _ _,
          fun _ => LookupFactorKeyBudget.pure _ _ _ _, LookupFactorKeyBudget.pure _ _ _ _⟩
      | some middle =>
        have extension := babyBearKeySwitchNttProgram_extends fieldFuel openingFuel parent world call.rows call.openings
          middle reached callChecked.2.1 callChecked.2.2.1 callChecked.2.2.2
        exact ih middle (fun other member => checked other (List.mem_cons_of_mem _ member))
          (NativeTranscriptFraming.of_extension framed extension)
    exact ⟨zeroHeaderBudget_bind _ _ _ _ early.compression late.compression,
      zeroHeaderBudget_bind _ _ _ _ early.reciprocal late.reciprocal,
      fun n => zeroHeaderBudget_bind _ _ _ _ (early.equality n) (late.equality n),
      zeroHeaderBudget_bind _ _ _ _ early.scalar late.scalar⟩

/-- The blind-rotation NTT stage excludes all four comparison streams. -/
theorem babyBearBlindRotationNttStage_streamExclusions (hadamard : BabyBearPbsHadamardCall)
    (fieldFuel openingFuel : ℕ) (calls : Fin 9 → BabyBearBlindRotationNttCall)
    (parent : Transcript) (world : World) (checked : ∀ slot, (calls slot).Checked)
    (framed : NativeTranscriptFraming.Framed parent) :
    ComparisonStreamKeyExclusions ((babyBearBlindRotationNttStage hadamard fieldFuel openingFuel calls).runFrom parent)
      world := by
  dsimp only [babyBearBlindRotationNttStage]
  split
  · exact runBabyBearBlindRotationNttCalls_streamExclusions fieldFuel openingFuel (List.ofFn calls)
      parent world (fun call member => by obtain ⟨slot, rfl⟩ := List.mem_ofFn.mp member; exact checked slot) framed
  · exact ⟨LookupFactorKeyBudget.pure _ _ _ _, LookupFactorKeyBudget.pure _ _ _ _,
      fun _ => LookupFactorKeyBudget.pure _ _ _ _, LookupFactorKeyBudget.pure _ _ _ _⟩

/-- The two monomial NTT calls exclude all four comparison streams. -/
theorem babyBearMonomialNttStage_streamExclusions (fieldFuel openingFuel : ℕ)
    (calls : Bool → BabyBearBlindRotationNttCall) (parent : Transcript) (world : World)
    (checked : ∀ side, (calls side).Checked) (framed : NativeTranscriptFraming.Framed parent) :
    ComparisonStreamKeyExclusions ((babyBearMonomialNttStage fieldFuel openingFuel calls).runFrom parent)
      world :=
  runBabyBearBlindRotationNttCalls_streamExclusions fieldFuel openingFuel [calls false, calls true]
    parent world (by
      intro call member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact checked false
      · exact checked true) framed

/-- The key-switch NTT stage excludes all four comparison streams. -/
theorem babyBearKeySwitchNttStage_streamExclusions (binding : NativeBabyBearKeySwitchBinding.Binding)
    (fieldFuel openingFuel : ℕ) (calls : Fin (NativeBabyBearLinearRisk.canonicalRadixDigitCount 5 (by decide) + 1) →
      BabyBearKeySwitchNttCall)
    (parent : Transcript) (world : World) (checked : ∀ slot, (calls slot).Checked)
    (framed : NativeTranscriptFraming.Framed parent) :
    ComparisonStreamKeyExclusions ((babyBearKeySwitchNttStage binding fieldFuel openingFuel calls).runFrom parent)
      world := by
  dsimp only [babyBearKeySwitchNttStage]
  split
  · exact runBabyBearKeySwitchNttCalls_streamExclusions fieldFuel openingFuel (List.ofFn calls)
      parent world (fun call member => by obtain ⟨slot, rfl⟩ := List.mem_ofFn.mp member; exact checked slot) framed
  · exact ⟨LookupFactorKeyBudget.pure _ _ _ _, LookupFactorKeyBudget.pure _ _ _ _,
      fun _ => LookupFactorKeyBudget.pure _ _ _ _, LookupFactorKeyBudget.pure _ _ _ _⟩

open NativeTranscript (utf8) in
open NativeBabyBearLookupLogBudget (OpeningFieldHeader) in
private theorem packedProductExclusions_of_headers {A : Type} (program : Program A) (world : World)
    (excluded : ∀ scope : OpeningFieldHeader,
      utf8 "packed zero atomic equality v4" ≠ scope.frame.label →
      utf8 "packed zero atomic first coins v4" ≠ scope.frame.label →
      utf8 "packed independent challenges" ≠ scope.frame.label →
      LookupFactorKeyBudget program world
        (fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some scope.frame) 0) :
    ComparisonStreamKeyExclusions program world := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact excluded ⟨EqualityInputSeparation.fieldFrame NativeLookupChallenge.hashLabel babyBearModulus 6,
      rfl, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact excluded ⟨EqualityInputSeparation.fieldFrame NativeLookupChallenge.reciprocalLabel babyBearModulus 6,
      rfl, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro n
    obtain ⟨keys, size, cover⟩ := excluded
      ⟨EqualityInputSeparation.fieldFrame NativeLookupEquality.pointLabel babyBearModulus (n * 6), rfl,
        by change NativeBabyBearSingleFieldInput.label ≠ NativeLookupEquality.pointLabel; decide +kernel,
        by change utf8 "mw batch random linear test" ≠ NativeLookupEquality.pointLabel; decide +kernel⟩
      (by change utf8 "packed zero atomic equality v4" ≠ NativeLookupEquality.pointLabel; decide +kernel)
      (by change utf8 "packed zero atomic first coins v4" ≠ NativeLookupEquality.pointLabel; decide +kernel)
      (by change utf8 "packed independent challenges" ≠ NativeLookupEquality.pointLabel; decide +kernel)
    exact ⟨keys, size, fun key offset raw header => cover key offset raw header.1⟩
  · obtain ⟨keys, size, cover⟩ := excluded ⟨NativeBabyBearScalarKey.fieldFrame,
      rfl, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    refine ⟨keys, size, ?_⟩
    intro key offset raw parsed
    obtain ⟨view, found⟩ := Option.isSome_iff_exists.mp parsed
    obtain ⟨bytes, valid⟩ := NativeBabyBearScalarKey.parse_sound key view found
    apply cover key offset raw
    rw [bytes, TranscriptFrame.decodeAll_encodeMany _ valid, Option.bind_some]
    simp only [NativeBabyBearScalarKey.View.frames, List.getLast?_append, List.getLast?_cons_cons,
      List.getLast?_singleton, Option.some_or]

private theorem monomialZeroCheck_excludesHeader (fuel : ℕ) (parent : Transcript)
    (first messages : NativePrefixCodec.Vector Row) (world : World) (header : TranscriptFrame.Frame)
    (eqLabel : NativeTranscript.utf8 "packed zero atomic equality v4" ≠ header.label)
    (mixLabel : NativeTranscript.utf8 "packed zero atomic first coins v4" ≠ header.label)
    (roundLabel : NativeTranscript.utf8 "packed independent challenges" ≠ header.label)
    (framed : NativeTranscriptFraming.Framed parent) :
    LookupFactorKeyBudget (babyBearMonomialProductZeroCheck fuel parent first messages) world
      (fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some header) 0 := by
  unfold babyBearMonomialProductZeroCheck
  let shape := babyBearHadamardShapeBytes 18 1 false
  apply zeroHeaderBudget_bind _ _ world _
    (babyBearPackedZeroStart_excludesHeader shape (by decide +kernel) fuel parent first 136 world header eqLabel mixLabel framed)
  cases reached : (run (babyBearPackedZeroStart shape fuel parent first 136) world).run.1 with
  | none => exact LookupFactorKeyBudget.pure _ world _ 0
  | some packet =>
    obtain ⟨points, coins, next⟩ := packet
    simp only [Option.elim_some]
    split
    next valid =>
      let assembled := babyBearExtractionCoins (fun i => (coins.values[i.val]?.getD 0 : BabyBear))
      let initial := PackedZeroFirst.reduce (babyBearExtractionFirstPolynomial first) assembled.1 assembled.2
      have extension := (babyBearMonomialStart_withoutNtt fuel world parent next first points coins reached).trans
        (babyBearMonomialTailParent_withoutNtt next initial)
      have widths := valid.2.2
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at widths
      have rowsFit (row : Row) (member : row ∈ messages.val) :
          (NativeBabyBearColumnAuthentication.rowCodec.encode row).length < TranscriptFrame.lengthLimit := by
        have bytes := babyBearRowBytes_le row
        rw [widths.2 row member] at bytes
        exact bytes.trans_lt (by decide)
      exact zeroHeaderBudget_bind _ _ world _
        (babyBearTailRounds_excludesHeader fuel 17 messages.val initial _ world header roundLabel
          (NativeTranscriptFraming.of_extension framed extension.extends) rowsFit)
        (LookupFactorKeyBudget.pure _ world _ 0)
    next _ => exact LookupFactorKeyBudget.pure _ world _ 0

open NativeBabyBearLookupLogBudget (OpeningFieldHeader) in
open NativeBabyBearLinearRisk (linearRawQuery linearRawClaim) in
private theorem monomialTerminal_excludesHeader (fuel : ℕ) (parent : Transcript) (world : World)
    (rotations : Fin 728 → Fin 2048) (calls : Bool → BabyBearBlindRotationNttCall)
    (claim : PackedZeroOracle.Subclaim BabyBear 8 17)
    (values : Bool → Fin 8 → BabyBear) (openings : Bool → BabyBearKeySwitchProductOpening)
    (scope : OpeningFieldHeader) (framed : NativeTranscriptFraming.Framed parent)
    (responsesFit : ∀ side, (NativeBabyBearSingleOpening.responsesCodec.encode (openings side).responses).length <
      TranscriptFrame.lengthLimit) :
    LookupFactorKeyBudget (babyBearMonomialProductTerminal fuel parent rotations calls claim values openings)
      world (fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some scope.frame) 0 := by
  dsimp only [babyBearMonomialProductTerminal]
  split
  · let source (side : Bool) := (calls side).openings true
    let openAt (side : Bool) := babyBearMonomialProductOpen fuel claim (source side) (values side) (openings side)
    have queryFits (side : Bool) :=
      radixLinearQuery_fits (claim.query babyBearExtractionNodes) (by decide) (by decide)
        (source side).root (values side)
    have covered (side : Bool) (input : Transcript) (valid : NativeTranscriptFraming.Framed input) :
        LookupFactorKeyBudget (openAt side input) world
          (fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some scope.frame) 0 :=
      singleOpening_excludesHeader (source side).parameters fuel
        (linearRawQuery (claim.query babyBearExtractionNodes) (by decide)) (linearRawClaim (values side))
        (openings side).responses input (source side).root (openings side).columns world
        scope.frame scope.kind scope.single scope.batch valid ⟨queryFits side, responsesFit side⟩
    apply zeroHeaderBudget_bind _ _ world _ (covered false parent framed)
    cases reached : (run (openAt false parent) world).run.1 with
    | none => exact LookupFactorKeyBudget.pure _ world _ 0
    | some next =>
      have extended := NativeBabyBearSingleOpening.verifyFromParametersTranscript_extends _ _ _ _ _ _ _ _ _ _
        (queryFits false) (responsesFit false) reached
      exact covered true next (NativeTranscriptFraming.of_extension framed extended)
  · exact LookupFactorKeyBudget.pure _ world _ 0

open NativeTranscript (utf8) in
open NativeBabyBearLookupLogBudget (OpeningFieldHeader) in
/-- The monomial product stage excludes the comparison streams through its ZeroCheck and openings. -/
theorem babyBearMonomialProductStage_streamExclusions
    (zeroFuel openingFuel : ℕ) (parent : Transcript) (world : World)
    (rotations : Fin 728 → Fin 2048) (calls : Bool → BabyBearBlindRotationNttCall)
    (first messages : NativePrefixCodec.Vector Row) (values : Bool → Fin 8 → BabyBear)
    (openings : Bool → BabyBearKeySwitchProductOpening)
    (framed : NativeTranscriptFraming.Framed parent)
    (responsesFit : ∀ side, (NativeBabyBearSingleOpening.responsesCodec.encode (openings side).responses).length <
      TranscriptFrame.lengthLimit) :
    ComparisonStreamKeyExclusions
      ((babyBearMonomialProductStage zeroFuel openingFuel rotations calls first messages values openings).runFrom parent)
      world := by
  apply packedProductExclusions_of_headers
  intro scope eqLabel mixLabel roundLabel
  dsimp only [babyBearMonomialProductStage, babyBearMonomialProductProgram]
  apply zeroHeaderBudget_bind _ _ world _
    (monomialZeroCheck_excludesHeader zeroFuel parent first messages world scope.frame eqLabel mixLabel roundLabel framed)
  cases reached : (run (babyBearMonomialProductZeroCheck zeroFuel parent first messages) world).run.1 with
  | none => exact LookupFactorKeyBudget.pure _ world _ 0
  | some result =>
    obtain ⟨claim, middle⟩ := result
    have extension :=
      (babyBearMonomialProductZeroCheck_withoutKeySwitch zeroFuel parent middle world first messages claim reached).extends
    exact monomialTerminal_excludesHeader openingFuel middle world rotations calls claim values openings scope
      (NativeTranscriptFraming.of_extension framed extension) responsesFit

open NativeBabyBearLookupRegistry (Source hashSources) in
private theorem keyProductStart_excludesHeader (fuel : ℕ) (parent : Transcript)
    (evaluations : Fin 8 → Source) (keys : Fin 7 → Source) (first messages : NativePrefixCodec.Vector Row)
    (world : World) (header : TranscriptFrame.Frame)
    (eqLabel : NativeTranscript.utf8 "packed zero atomic equality v4" ≠ header.label)
    (mixLabel : NativeTranscript.utf8 "packed zero atomic first coins v4" ≠ header.label)
    (roundLabel : NativeTranscript.utf8 "packed independent challenges" ≠ header.label)
    (framed : NativeTranscriptFraming.Framed parent) :
    LookupFactorKeyBudget (babyBearKeySwitchProductStart fuel parent evaluations keys first messages) world (fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some header) 0 := by
  let eligible := fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some header
  have finish (pairs : List NativeCanonicalLookupWire.Source) (count : pairs.length = 15) :
      LookupFactorKeyBudget
        (if fits : pairs.length < 2 ^ 64 then
          babyBearKeySwitchProductZeroCheck fuel (babyBearKeySwitchProductBinding parent ⟨pairs, fits⟩)
            first messages
        else .pure none) world eligible 0 := by
    have sized : pairs.length < 2 ^ 64 := by rw [count]; decide
    rw [dite_eq_left sized]
    let original : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source := ⟨pairs, sized⟩
    let bound := babyBearKeySwitchProductBinding parent original
    have frame := babyBearKeySwitchProductBinding_frameValid original count
    have boundFramed : NativeTranscriptFraming.Framed bound :=
      NativeTranscriptFraming.absorb parent framed 1 NativeRootInputView.relationLabel
        (NativeRootInputView.relationBindingCodec.encode (babyBearKeySwitchProductBindingFields original)) frame
    let shape := babyBearHadamardShapeBytes 8 7 false
    let reducedShape := babyBearHadamardShapeBytes 7 7 true
    change LookupFactorKeyBudget (babyBearKeySwitchProductZeroCheck fuel bound first messages) world eligible 0
    unfold babyBearKeySwitchProductZeroCheck babyBearPackedZeroCheck
    apply zeroHeaderBudget_bind _ _ world _
      (babyBearPackedZeroReduce_excludesHeader shape (by decide +kernel) fuel bound first world header eqLabel mixLabel boundFramed)
    cases reached : (run (babyBearPackedZeroReduce shape fuel bound first) world).run.1 with
    | none => exact LookupFactorKeyBudget.pure _ world _ 0
    | some reduced =>
      have extended := (babyBearPackedZeroReduce_withoutKeySwitch shape fuel bound first world reduced
        (by decide +kernel) reached).extends
      exact babyBearPackedZeroTail_excludesHeader reducedShape (by decide +kernel) fuel reduced messages world
        header roundLabel (NativeTranscriptFraming.of_extension boundFramed extended)
  unfold babyBearKeySwitchProductStart
  dsimp only
  split
  · apply bind_hashSources_budget
    exact finish _ ((NativeBabyBearLookupRegistry.hashSources_length _ world).trans
      (babyBearKeySwitchProductSources_length evaluations keys))
  · exact LookupFactorKeyBudget.pure _ world _ 0


open NativeBabyBearLookupRegistry (Source) in
open NativeBabyBearLookupLogBudget (OpeningFieldHeader) in
open NativeBabyBearLinearRisk (linearRawQuery linearRawClaim) in
private theorem keyProductOpenLoop_excludesHeader (fuel : ℕ) (claim : PackedZeroOracle.Subclaim BabyBear 8 7)
    (sources : PBSHadamard.Factor 7 → Source) (values : PBSHadamard.Factor 7 → Fin 8 → BabyBear)
    (openings : PBSHadamard.Factor 7 → BabyBearKeySwitchProductOpening)
    (factors : List (PBSHadamard.Factor 7)) (parent : Transcript) (world : World) (scope : OpeningFieldHeader)
    (framed : NativeTranscriptFraming.Framed parent)
    (responsesFit : ∀ factor, (NativeBabyBearSingleOpening.responsesCodec.encode (openings factor).responses).length <
      TranscriptFrame.lengthLimit) :
    LookupFactorKeyBudget (babyBearKeySwitchProductOpenLoop fuel claim sources values openings factors parent)
      world (fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some scope.frame) 0 := by
  induction factors generalizing parent with
  | nil => exact LookupFactorKeyBudget.pure _ _ _ _
  | cons factor rest ih =>
    rw [babyBearKeySwitchProductOpenLoop]
    let source := sources factor
    let query := linearRawQuery (claim.query babyBearExtractionNodes) (by decide)
    have fits := radixLinearQuery_fits (claim.query babyBearExtractionNodes) (by decide) (by decide)
      source.root (values factor)
    apply zeroHeaderBudget_bind _ _ world _ (singleOpening_excludesHeader source.parameters fuel query
      (linearRawClaim (values factor)) (openings factor).responses parent source.root (openings factor).columns
      world scope.frame scope.kind scope.single scope.batch framed ⟨fits, responsesFit factor⟩)
    let verify := NativeBabyBearSingleOpening.verifyFromParametersTranscript source.parameters fuel query
      (linearRawClaim (values factor)) (openings factor).responses parent source.root (openings factor).columns
    change LookupFactorKeyBudget ((run verify world).run.1.elim (.pure none)
      (babyBearKeySwitchProductOpenLoop fuel claim sources values openings rest)) world _ 0
    cases reached : (run verify world).run.1 with
    | none => exact LookupFactorKeyBudget.pure _ _ _ _
    | some next =>
      have extension := NativeBabyBearSingleOpening.verifyFromParametersTranscript_extends _ _ _ _ _ _ _ _ _ _
        fits (responsesFit factor) reached
      exact ih next (NativeTranscriptFraming.of_extension framed extension)

open NativeBabyBearLookupRegistry (Source) in
/-- The checked key-switch product excludes comparison keys on the complete verifier run. -/
theorem babyBearKeySwitchProductStage_streamExclusions (binding : NativeBabyBearKeySwitchBinding.Binding)
    (zeroFuel openingFuel : ℕ) (evaluations : Fin 8 → Source) (call : BabyBearKeySwitchProductCall)
    (parent : Transcript) (world : World) (framed : NativeTranscriptFraming.Framed parent)
    (responsesFit : ∀ factor, (NativeBabyBearSingleOpening.responsesCodec.encode (call.openings factor).responses).length <
      TranscriptFrame.lengthLimit) :
    ComparisonStreamKeyExclusions
      ((babyBearKeySwitchProductStage binding zeroFuel openingFuel evaluations call).runFrom parent) world := by
  apply packedProductExclusions_of_headers
  intro scope eqLabel mixLabel roundLabel
  dsimp only [babyBearKeySwitchProductStage]
  split
  · unfold babyBearKeySwitchProductProgram
    apply zeroHeaderBudget_bind _ _ world _
      (keyProductStart_excludesHeader zeroFuel parent evaluations call.keys call.first call.messages world
        scope.frame eqLabel mixLabel roundLabel framed)
    cases reached : (run (babyBearKeySwitchProductStart zeroFuel parent evaluations call.keys
      call.first call.messages) world).run.1 with
    | none => exact LookupFactorKeyBudget.pure _ _ _ _
    | some result =>
      obtain ⟨claim, middle⟩ := result
      dsimp only
      split
      · have startExt := babyBearKeySwitchProductStart_withoutKeySwitch zeroFuel parent world evaluations
          call.keys call.first call.messages claim middle reached
        have valuesExt := bindBabyBearKeySwitchProductValues_withoutKeySwitch middle call.values
        exact keyProductOpenLoop_excludesHeader openingFuel claim
          (babyBearKeySwitchProductSource evaluations call.keys) call.values call.openings _ _ world scope
          (NativeTranscriptFraming.of_extension framed (startExt.trans valuesExt).extends) responsesFit
      · exact LookupFactorKeyBudget.pure _ _ _ _
  · exact LookupFactorKeyBudget.pure _ _ _ _

open NativeTranscript (utf8 appendBytes) in
private theorem hadamardZeroTail_excludesHeader (fuel : ℕ) (reduced : BabyBearPbsHadamardReduction)
    (messages : NativePrefixCodec.Vector Row) (world : World) (header : TranscriptFrame.Frame)
    (roundLabel : NativeTranscript.utf8 "packed independent challenges" ≠ header.label)
    (framed : NativeTranscriptFraming.Framed reduced.parent) :
    LookupFactorKeyBudget (babyBearPbsHadamardZeroTail fuel reduced messages) world (fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some header) 0 := by
  unfold babyBearPbsHadamardZeroTail babyBearPbsHadamardTailParent
  split
  · rename_i valid
    have rowsFit (row : Row) (member : row ∈ messages.val) :
        (NativeBabyBearColumnAuthentication.rowCodec.encode row).length < TranscriptFrame.lengthLimit := by
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at valid
      have bytes := babyBearRowBytes_le row
      rw [valid.2 row member] at bytes
      exact bytes.trans_lt (by decide)
    let shapeParent := appendBytes reduced.parent (utf8 "packed sumcheck v1") babyBearPbsHadamardReducedShapeBytes
    have shapeFramed : NativeTranscriptFraming.Framed shapeParent :=
      NativeTranscriptFraming.absorb reduced.parent framed 1 _ _ ⟨by
        change (utf8 "packed sumcheck v1").length < TranscriptFrame.lengthLimit
        decide +kernel, by decide +kernel⟩
    let row := NativeBabyBearLinearRisk.linearRawClaim reduced.claim
    have claimFits : (NativeBabyBearColumnAuthentication.rowCodec.encode row).length < TranscriptFrame.lengthLimit := by
      have bytes := babyBearRowBytes_le row
      rw [show row.val.length = 8 from List.length_ofFn] at bytes
      exact bytes.trans_lt (by decide)
    exact zeroHeaderBudget_bind _ _ world _
      (babyBearTailRounds_excludesHeader fuel 17 messages.val reduced.claim _ world header roundLabel
        (NativeTranscriptFraming.absorb shapeParent shapeFramed 1 _ _ ⟨by
          change (utf8 "packed claimed sum").length < TranscriptFrame.lengthLimit
          decide +kernel, claimFits⟩) rowsFit)
      (LookupFactorKeyBudget.pure _ world _ 0)
  · exact LookupFactorKeyBudget.pure _ world _ 0

private theorem hadamardZeroCheck_excludesHeader (fuel : ℕ) (parent : Transcript)
    (first messages : NativePrefixCodec.Vector Row) (world : World) (header : TranscriptFrame.Frame)
    (eqLabel : NativeTranscript.utf8 "packed zero atomic equality v4" ≠ header.label)
    (mixLabel : NativeTranscript.utf8 "packed zero atomic first coins v4" ≠ header.label)
    (roundLabel : NativeTranscript.utf8 "packed independent challenges" ≠ header.label)
    (framed : NativeTranscriptFraming.Framed parent) :
    LookupFactorKeyBudget (babyBearPbsHadamardZeroCheck fuel parent first messages) world (fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some header) 0 := by
  have reduction : LookupFactorKeyBudget (babyBearPbsHadamardZeroReduce fuel parent first) world (fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some header) 0 := by
    unfold babyBearPbsHadamardZeroReduce
    refine zeroHeaderBudget_bind _ _ world _ ?_ ?_
    · exact babyBearPackedZeroStart_excludesHeader babyBearPbsHadamardShapeBytes (by decide +kernel)
        fuel parent first 136 world header eqLabel mixLabel framed
    · exact LookupFactorKeyBudget.pure _ world _ 0
  unfold babyBearPbsHadamardZeroCheck
  apply zeroHeaderBudget_bind _ _ world _ reduction
  cases reached : (run (babyBearPbsHadamardZeroReduce fuel parent first) world).run.1 with
  | none => exact LookupFactorKeyBudget.pure _ world _ 0
  | some reduced =>
    have extended := babyBearPbsHadamardZeroReduce_withoutKeySwitch fuel parent first world reduced reached
    exact hadamardZeroTail_excludesHeader fuel reduced messages world header roundLabel
      (NativeTranscriptFraming.of_extension framed extended.extends)


open NativeBabyBearLookupRegistry (Source hashSources) in
private theorem hadamardStart_excludesHeader (fuel : ℕ) (call : BabyBearPbsHadamardCall)
    (sources : List Source) (sourceCount : sources.length = 17)
    (parent : Transcript) (world : World) (header : TranscriptFrame.Frame)
    (eqLabel : NativeTranscript.utf8 "packed zero atomic equality v4" ≠ header.label)
    (mixLabel : NativeTranscript.utf8 "packed zero atomic first coins v4" ≠ header.label)
    (roundLabel : NativeTranscript.utf8 "packed independent challenges" ≠ header.label)
    (framed : NativeTranscriptFraming.Framed parent) :
    LookupFactorKeyBudget (babyBearPbsHadamardStartFromSources fuel call sources parent) world (fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some header) 0 := by
  let hashed := hashSources sources
  let runSources := (run hashed world).run.1
  have count : runSources.length = 17 := by
    change (run (hashSources sources) world).run.1.length = 17
    rw [NativeBabyBearLookupRegistry.hashSources_length, sourceCount]
  have sized : runSources.length < 2 ^ 64 := by rw [count]; decide
  let original : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source := ⟨runSources, sized⟩
  let bound := babyBearPbsHadamardBinding parent original
  unfold babyBearPbsHadamardStartFromSources
  change LookupFactorKeyBudget (if sources.all _ then _ else _) world (fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some header) 0
  split
  · apply bind_hashSources_budget
    change LookupFactorKeyBudget
      (if enough : runSources.length < 2 ^ 64 then
        babyBearPbsHadamardZeroCheck fuel (babyBearPbsHadamardBinding parent ⟨runSources, enough⟩)
          call.first call.messages
      else .pure none) world (fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some header) 0
    rw [dite_eq_left sized]
    change LookupFactorKeyBudget (babyBearPbsHadamardZeroCheck fuel bound call.first call.messages) world (fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some header) 0
    have originalCount : original.val.length = 17 := count
    have boundFramed := babyBearPbsHadamardBinding_framed parent original originalCount framed
    exact hadamardZeroCheck_excludesHeader fuel bound call.first call.messages world header eqLabel mixLabel roundLabel boundFramed
  · exact LookupFactorKeyBudget.pure _ world _ 0


open NativeBabyBearLookupRegistry (Source) in
open NativeBabyBearLookupLogBudget (OpeningFieldHeader) in
open NativeBabyBearLinearRisk (linearRawQuery linearRawClaim) in
private theorem hadamardOpenings_excludesHeader (fuel : ℕ) (claim : PackedZeroOracle.Subclaim BabyBear 8 17)
    (call : BabyBearPbsHadamardCall) (sources : List Source) (slots : List (Fin 17))
    (parent : Transcript) (world : World) (scope : OpeningFieldHeader)
    (framed : NativeTranscriptFraming.Framed parent)
    (responsesFit : ∀ slot, (NativeBabyBearSingleOpening.responsesCodec.encode (call.openings slot).responses).length <
      TranscriptFrame.lengthLimit) :
    LookupFactorKeyBudget (babyBearPbsHadamardOpenings fuel claim call sources slots parent) world
      (fun key => (TranscriptFrame.decodeAll key).bind List.getLast? = some scope.frame) 0 := by
  induction sources generalizing slots parent with
  | nil => cases slots <;> exact LookupFactorKeyBudget.pure _ _ _ _
  | cons source rest ih =>
    cases slots with
    | nil => exact LookupFactorKeyBudget.pure _ _ _ _
    | cons slot slots =>
      rw [babyBearPbsHadamardOpenings]
      let query := linearRawQuery (claim.query babyBearExtractionNodes) (by decide)
      let opening := call.openings slot
      let verify := NativeBabyBearSingleOpening.verifyFromParametersTranscript source.parameters fuel query
        (linearRawClaim (call.values slot)) opening.responses parent source.root opening.columns
      have fits := radixLinearQuery_fits (claim.query babyBearExtractionNodes) (by decide) (by decide)
        source.root (call.values slot)
      apply zeroHeaderBudget_bind _ _ world _ (singleOpening_excludesHeader source.parameters fuel query
        (linearRawClaim (call.values slot)) opening.responses parent source.root opening.columns world
        scope.frame scope.kind scope.single scope.batch framed ⟨fits, responsesFit slot⟩)
      cases reached : (run verify world).run.1 with
      | none => exact LookupFactorKeyBudget.pure _ _ _ _
      | some next =>
        have extension := NativeBabyBearSingleOpening.verifyFromParametersTranscript_extends _ _ _ _ _ _ _ _ _ _
          fits (responsesFit slot) reached
        exact ih slots next (NativeTranscriptFraming.of_extension framed extension)

/-- The complete Hadamard stage excludes comparison keys, including on rejection. -/
theorem babyBearPbsHadamardStage_streamExclusions (fieldFuel openingFuel : ℕ) (call : BabyBearPbsHadamardCall)
    (parent : Transcript) (world : World) (framed : NativeTranscriptFraming.Framed parent)
    (responsesFit : ∀ slot, (NativeBabyBearSingleOpening.responsesCodec.encode (call.openings slot).responses).length <
      TranscriptFrame.lengthLimit) :
    ComparisonStreamKeyExclusions ((babyBearPbsHadamardStage fieldFuel openingFuel call).runFrom parent) world := by
  apply packedProductExclusions_of_headers
  intro scope eqLabel mixLabel roundLabel
  let sources := babyBearPbsHadamardSources call.evaluations call.keys
  have count : sources.length = 17 := NativeGoldPbsHadamardSources.ordered_length 8 call.evaluations call.keys
  dsimp only [babyBearPbsHadamardStage, babyBearPbsHadamardProgram]
  apply zeroHeaderBudget_bind _ _ world _
    (hadamardStart_excludesHeader fieldFuel call sources count parent world scope.frame eqLabel mixLabel roundLabel framed)
  cases reached : (run (babyBearPbsHadamardStartFromSources fieldFuel call sources parent) world).run.1 with
  | none => exact LookupFactorKeyBudget.pure _ _ _ _
  | some result =>
    obtain ⟨claim, middle⟩ := result
    dsimp only [Option.elim, babyBearPbsHadamardTerminal]
    split
    · have startExt := babyBearPbsHadamardStartFromSources_withoutKeySwitch fieldFuel call sources count parent middle
        world claim reached
      have valuesExt := babyBearPbsHadamardBindValues_withoutKeySwitch middle call
      exact hadamardOpenings_excludesHeader openingFuel claim call sources (List.finRange 17) _ world scope
        (NativeTranscriptFraming.of_extension framed (startExt.trans valuesExt).extends) responsesFit
    · exact LookupFactorKeyBudget.pure _ _ _ _

open NativeBabyBearLookupRegistry (VerifierStage runVerifierStages) in
/-- Combine opening coverage across a split, with the continuation covered at its actual input. -/
theorem runVerifierStages_append_openingBatchCoverage
    (first later : List VerifierStage) (parent : Transcript) (world : World)
    (profile : NativeRootMessage.Digest) (fields extraFields : ENNReal)
    (single extraSingle batch extraBatch : ℕ)
    (before : OpeningCoverage (runVerifierStages first parent) world profile fields single ∧
      BatchCoverage (runVerifierStages first parent) world batch)
    (after : ∀ middle, (run (runVerifierStages first parent) world).run.1 = some middle →
      OpeningCoverage (runVerifierStages later middle) world profile extraFields extraSingle ∧
      BatchCoverage (runVerifierStages later middle) world extraBatch) :
    OpeningCoverage (runVerifierStages (first ++ later) parent) world profile
      (fields + extraFields) (single + extraSingle) ∧
    BatchCoverage (runVerifierStages (first ++ later) parent) world (batch + extraBatch) := by
  have order : runVerifierStages (first ++ later) parent =
      bind (runVerifierStages first parent) (fun result => result.elim (.pure none) (runVerifierStages later)) := by
    clear before after
    induction first generalizing parent with
    | nil => rfl
    | cons stage rest ih =>
      simp only [List.cons_append, runVerifierStages, NativeProgramComposition.bind_assoc]
      congr 1
      funext result
      cases result with
      | none => rfl
      | some next => exact ih next
  rw [order]
  exact ⟨openingCoverage_then _ _ world profile _ _ _ _ before.1 (fun middle reached => (after middle reached).1),
    nttBatchCoverage_then _ _ world _ _ before.2 (fun middle reached => (after middle reached).2)⟩

open NativeBabyBearLookupRegistry (Invocation runVerifierStages Source) in
open NativeBabyBearLookupLogBudget (ComparisonCompressionFrames) in
/-- The comparison frames supply opening coverage at the transcript that reaches the lookup. -/
theorem comparisonFrames_openingBatchCoverage
    {call : Invocation} {parent : Transcript} {world : World}
    {helperRole sourceRole : NativeBrakedownCalibration.Role}
    (frames : ComparisonCompressionFrames call parent world helperRole sourceRole)
    (width : call.helper.width.val = NativeBrakedownCalibration.testWidth .babyBear helperRole) :
    let stage := call.stage helperRole sourceRole
    OpeningCoverage (runVerifierStages [stage] parent) world parent.profile stage.fieldBudget stage.columnBudget ∧
    BatchCoverage (runVerifierStages [stage] parent) world stage.indexBudget := by
  intro stage
  let fits := frames.callFits
  obtain ⟨field, batch, single, preserves⟩ := call.stage_coverage helperRole sourceRole parent world fits.framed
    fits.preflight fits.grouped fits.flat frames.roots frames.statement frames.rounds frames.terminal
    fits.built width fits.quota (fun slot inRange => (fits.calibrated slot inRange).built) fits.opening
  have combined : OpeningCoverage (stage.runFrom parent) world parent.profile stage.fieldBudget stage.columnBudget ∧
      BatchCoverage (stage.runFrom parent) world stage.indexBudget :=
    ⟨⟨field, single, fun output accepted => (preserves output accepted).2.2⟩,
      ⟨batch, fun output accepted => (preserves output accepted).2.1⟩⟩
  have order : (run (runVerifierStages [stage] parent) world).run = (run (stage.runFrom parent) world).run := by
    simp only [runVerifierStages, OracleProgram.run_bind, ObservationReplay.run_bind]
    cases (run (stage.runFrom parent) world).run with
    | mk result log =>
      cases result <;> simp only [Option.elim_none, Option.elim_some, OracleProgram.run,
        CanonicalTranscriptSampler.run_pure, List.append_nil]
  simpa only [OpeningCoverage, BatchCoverage, ClosedByteMachineBabyBearFieldWork.OpeningKeyBudget,
    NativeBabyBearSingleIndexCut.ColumnKeyBudget, NativeBabyBearBatchIndexKey.KeyBudget, order] using combined

open NativeBabyBearLookupRegistry (VerifierStage runVerifierStages) in
/-- Opening coverage and transcript validity for a composed verifier prefix. -/
@[expose] def FramedOpeningCoverage (stages : List VerifierStage) (parent : Transcript) (world : World)
    (profile : NativeRootMessage.Digest) : Prop :=
  OpeningCoverage (runVerifierStages stages parent) world profile
    (stages.map VerifierStage.fieldBudget).sum (stages.map VerifierStage.columnBudget).sum ∧
  BatchCoverage (runVerifierStages stages parent) world (stages.map VerifierStage.indexBudget).sum ∧
  ∀ output, (run (runVerifierStages stages parent) world).run.1 = some output →
    NativeTranscriptFraming.Framed output ∧ output.profile = profile

open NativeBabyBearLookupRegistry (VerifierStage runVerifierStages) in
/-- Extend an executed opening prefix, preserving coverage even when the prefix rejects. -/
theorem FramedOpeningCoverage.append
    {first later : List VerifierStage} {parent : Transcript} {world : World}
    {profile : NativeRootMessage.Digest}
    (before : FramedOpeningCoverage first parent world profile)
    (after : ∀ middle, (run (runVerifierStages first parent) world).run.1 = some middle →
      NativeTranscriptFraming.Framed middle → middle.profile = profile →
      FramedOpeningCoverage later middle world profile) :
    FramedOpeningCoverage (first ++ later) parent world profile := by
  have covered := runVerifierStages_append_openingBatchCoverage first later parent world profile
    _ _ _ _ _ _ ⟨before.1, before.2.1⟩ (by
      intro middle reached
      have ready := before.2.2 middle reached
      have tail := after middle reached ready.1 ready.2
      exact ⟨tail.1, tail.2.1⟩)
  constructor
  · simpa only [List.map_append, List.sum_append] using covered.1
  constructor
  · simpa only [List.map_append, List.sum_append] using covered.2
  · intro output accepted
    obtain ⟨middle, reached, finished, _⟩ :=
      acceptedSchedule_splitTrace first later parent output world accepted
    have ready := before.2.2 middle reached
    exact (after middle reached ready.1 ready.2).2.2 output finished

open NativeBabyBearLookupRegistry (VerifierStage runVerifierStages) in
/-- Uniform checks for the arithmetic stages supply both budgets and framing for a segment. -/
theorem FramedOpeningCoverage.of_stages
    (stages : List VerifierStage) (parent : Transcript) (world : World) (profile : NativeRootMessage.Digest)
    (framed : NativeTranscriptFraming.Framed parent) (same : parent.profile = profile)
    (covered : ∀ stage ∈ stages, ∀ input,
      NativeTranscriptFraming.Framed input → input.profile = profile →
      OpeningCoverage (stage.runFrom input) world profile stage.fieldBudget stage.columnBudget ∧
      BatchCoverage (stage.runFrom input) world stage.indexBudget ∧
      (∀ output, (run (stage.runFrom input) world).run.1 = some output →
        NativeTranscriptFraming.Framed output ∧ output.profile = profile)) :
    FramedOpeningCoverage stages parent world profile := by
  let valid := fun input : Transcript => NativeTranscriptFraming.Framed input ∧ input.profile = profile
  have initial : valid parent := ⟨framed, same⟩
  have each : ∀ stage ∈ stages, ∀ input, valid input →
      OpeningCoverage (stage.runFrom input) world profile stage.fieldBudget stage.columnBudget ∧
      BatchCoverage (stage.runFrom input) world stage.indexBudget ∧
      (∀ output, (run (stage.runFrom input) world).run.1 = some output → valid output) :=
    fun stage member input ready => covered stage member input ready.1 ready.2
  obtain ⟨opening, batch⟩ := runVerifierStages_openingBatchCoverage stages parent world profile valid initial each
  exact ⟨opening, batch, runVerifierStages_preserves stages parent initial
    (fun stage member input ready => (each stage member input ready).2.2)⟩

open NativeBabyBearLookupRegistry (hashSources) in
open NativeBabyBearLinearRisk (canonicalRadixDigitCount verifyCanonicalRadixLinear CanonicalRadixLayout) in
open NativeBabyBearColumnChecks (BatchParameters) in
open NativeRootMessage (Digest) in
/-- An empty radix registry rejects after hashing, so it needs no opening calibration. -/
theorem babyBearRadixLinearStage_emptyRegistry_openingBatchCoverage
    (parameters : BatchParameters) (role : NativeBrakedownCalibration.Role)
    (bits : ℕ) (calibrated : bits = 5 ∨ bits = 8) (positive : 0 < bits)
    (count fieldFuel openingFuel : ℕ) (countFits : count < 2 ^ 64) (root : Digest)
    (values : Fin (2 * canonicalRadixDigitCount bits positive + 2) → Fin 8 → BabyBear)
    (responses : Fin (2 * canonicalRadixDigitCount bits positive + 2) → NativeBabyBearSingleOpening.Responses)
    (columns : Fin (2 * canonicalRadixDigitCount bits positive + 2) →
      List NativeBabyBearColumnAuthentication.Column)
    (parent : Transcript) (world : World) :
    let stage := babyBearRadixLinearStage parameters role bits calibrated positive count fieldFuel openingFuel
      countFits root [] [] values responses columns
    OpeningCoverage (stage.runFrom parent) world parent.profile stage.fieldBudget stage.columnBudget ∧
    BatchCoverage (stage.runFrom parent) world stage.indexBudget := by
  intro stage
  have reject (key : NativeCanonicalLookupWire.Source) :
      verifyCanonicalRadixLinear parameters fieldFuel openingFuel count countFits parent bits calibrated positive
        key [] [] values responses columns = .pure none := by
    have noLayout : CanonicalRadixLayout.checked (canonicalRadixDigitCount bits positive) key [] [] = none := by
      simp [CanonicalRadixLayout.checked]
    simp only [verifyCanonicalRadixLinear, noLayout, Option.isSome_none, Bool.false_eq_true, ite_false]
  constructor
  · dsimp only [stage, babyBearRadixLinearStage, linearPrefix]
    apply openingCoverage_hashSources
    split
    · rename_i key found
      apply openingCoverage_hashSources
      apply openingCoverage_hashSources
      change OpeningCoverage (verifyCanonicalRadixLinear parameters fieldFuel openingFuel count countFits parent
        bits calibrated positive key [] [] values responses columns) world parent.profile _ _
      rw [reject]
      exact openingCoverage_reject _ _ _ _
    · exact openingCoverage_reject _ _ _ _
  · dsimp only [stage, babyBearRadixLinearStage, linearPrefix]
    apply batchCoverage_hashSources
    split
    · rename_i key found
      apply batchCoverage_hashSources
      apply batchCoverage_hashSources
      change BatchCoverage (verifyCanonicalRadixLinear parameters fieldFuel openingFuel count countFits parent
        bits calibrated positive key [] [] values responses columns) world _
      rw [reject]
      exact batchCoverage_reject _ _
    · exact batchCoverage_reject _ _

end FormalProof4FHE.HasteBoots.NativeBabyBearRadixProgram
