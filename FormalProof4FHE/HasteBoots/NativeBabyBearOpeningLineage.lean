module

public import FormalProof4FHE.HasteBoots.NativeBabyBearSingleOpening
public import FormalProof4FHE.HasteBoots.NativeRootExtensionMentions
public import FormalProof4FHE.HasteBoots.ReceiptFrameView
import all Init.Data.String.Defs

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeBabyBearOpeningLineage

open NativeFields (babyBearModulus)
open NativeRootMessage (Digest)
open NativeUsizeMessage (Usize)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
open OracleProgram (Program run bind)
open NativeBabyBearColumnChecks (BatchParameters)
open NativeBabyBearColumnAuthentication (Row)
noncomputable section

open NativeTranscript (utf8 appendBytes) in
open NativeRootExtensionMentions (ExtendsWithoutKeySwitch) in
theorem babyBear_append_withoutKeySwitch (parent : Transcript)
    (label message : InputIndexedOracle.Input)
    (labelFits : label.length < TranscriptFrame.lengthLimit)
    (fits : message.length < TranscriptFrame.lengthLimit)
    (different : label ≠ NativeBabyBearKeySwitchBinding.label) :
    ExtendsWithoutKeySwitch parent (appendBytes parent label message) :=
  ExtendsWithoutKeySwitch.absorb parent ⟨1, label, message⟩ ⟨labelFits, fits⟩ (fun same => different same.2)

open NativeTranscript (utf8 appendBytes) in
open NativeRootExtensionMentions (ExtendsWithoutKeySwitch) in
theorem babyBearPrime_pending_withoutKeySwitch (parent : Transcript) (label : InputIndexedOracle.Input)
    (count : Usize) (labelFits : label.length < TranscriptFrame.lengthLimit) :
    ExtendsWithoutKeySwitch parent (NativePrimeRequest.phase babyBearModulus parent .vector label count).pending := by
  have typed := ExtendsWithoutKeySwitch.absorb parent
    ⟨1, utf8 "typed request kind", TypedFieldRequest.kindBytes .vector⟩
    (by unfold TranscriptFrame.Valid; decide +kernel) (by decide +kernel)
  have kind := ExtendsWithoutKeySwitch.absorb (TypedFieldRequest.prepare parent .vector)
    ⟨1, utf8 "field challenge kind", utf8 "prime vector"⟩
    (by unfold TranscriptFrame.Valid; decide +kernel) (by decide +kernel)
  have begun := ExtendsWithoutKeySwitch.absorb (NativePrimeRequest.prepare parent .vector)
    ⟨4, label, TranscriptFrame.littleEndian 16 babyBearModulus ++ TranscriptFrame.littleEndian 8 count.val⟩
    ⟨labelFits, by simp only [List.length_append, TranscriptFrame.littleEndian_length]; decide +kernel⟩
    (fun different => (by decide : (4 : Fin 9) ≠ 1) different.1)
  exact (typed.trans kind).trans begun

open NativeRootExtensionMentions (ExtendsWithoutKeySwitch) in
theorem babyBearPrime_finished_withoutKeySwitch (world : World) (fuel : ℕ) (parent : Transcript)
    (label : InputIndexedOracle.Input) (count : Usize) (sampled : NativeFieldVector.State) (next : Transcript)
    (labelFits : label.length < TranscriptFrame.lengthLimit)
    (finished : (run (NativePrimeRequest.request babyBearModulus fuel parent .vector label count) world).run.1 =
      .finished sampled next) : ExtendsWithoutKeySwitch parent next := by
  rw [NativePrimeRequest.request_eq_collector] at finished
  obtain ⟨_, executed, done, _⟩ := NativeFieldReceipt.finished_origin babyBearModulus fuel count.val
    (NativePrimeRequest.prepare parent .vector) label world sampled next finished
  let phase := NativePrimeRequest.phase babyBearModulus parent .vector label count
  have fields := NativeTranscriptExtension.execute_fields babyBearModulus fuel
    (NativeFieldVector.initial phase count.val) world
  have stateAt : (NativeFieldVector.execute babyBearModulus fuel
      (NativeFieldVector.initial phase count.val) world).1 = sampled := congrArg Prod.fst executed
  rw [stateAt] at fields
  change sampled.phase.pending = phase.pending ∧ sampled.phase.label = label at fields
  have pending := babyBearPrime_pending_withoutKeySwitch parent label count labelFits
  have valid : TranscriptFrame.Valid (ReceiptFrameView.frame world sampled.phase) := by
    constructor
    · change sampled.phase.label.length < TranscriptFrame.lengthLimit
      rw [fields.2]
      exact labelFits
    · change (NativeTranscript.receipt world sampled.phase.consumed).run.1.length < _
      rw [NativeTranscript.receipt_length]
      decide +kernel
  have absorbed := ExtendsWithoutKeySwitch.absorb sampled.phase.pending
    (ReceiptFrameView.frame world sampled.phase) valid (fun different => by
      have kindEq : (5 : Fin 9) = 1 := different.1
      contradiction)
  rw [done]
  exact (fields.1.symm ▸ pending).trans absorbed

open NativeTranscript (utf8) in
open NativeRootExtensionMentions (ExtendsWithoutKeySwitch) in
theorem babyBearIndex_accepted_withoutKeySwitch (parent : Transcript) (label : InputIndexedOracle.Input)
    (domain count : Usize) (world : World) (result : NativeIndexRequest.Result)
    (labelFits : label.length < TranscriptFrame.lengthLimit)
    (accepted : (run (NativeIndexRequest.request parent label domain count) world).run.1 = some result) :
    ExtendsWithoutKeySwitch parent result.transcript := by
  apply ExtendsWithoutKeySwitch.of_avoiding
    (NativePrimeIndexExtension.index_accepted parent label domain count world result labelFits accepted)
  intro message
  exact NativePrimeIndexExtension.index_accepted_avoiding
    ⟨1, NativeBabyBearKeySwitchBinding.label, message⟩ parent label domain count world result labelFits
    (by change NativeBabyBearKeySwitchBinding.label ≠ utf8 "index domain"; decide +kernel)
    (by change (1 : Fin 9) ≠ 2; decide) (by change (1 : Fin 9) ≠ 3; decide) accepted

open NativeBabyBearSingleOpening in
open NativeBabyBearColumnChecks (RawQuery QueryPair contextInput) in
open NativeBrakedownParameters (Geometry) in
open NativeBabyBearColumnAuthentication (Column) in
open NativeTranscript (utf8) in
open NativeRootExtensionMentions (ExtendsWithoutKeySwitch) in
private theorem babyBearSingleResponses_withoutKeySwitch (g : Geometry) (width coefficientBlocks left : ℕ)
    (query : List (QueryPair width)) (claim : Row) (raw : Responses)
    (randomValues : List NativeFieldRepresentation.BabyWord) (parent : Transcript)
    (count domain : NativeUsizeMessage.Usize) (root : Digest) (columns : List Column)
    (world : World) (next : Transcript)
    (fits : (responsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (accepted : (run (verifyResponsesTranscript g width coefficientBlocks left query claim raw randomValues parent
      count domain root columns) world).run.1 = some next) :
    ExtendsWithoutKeySwitch parent next := by
  unfold verifyResponsesTranscript at accepted
  dsimp only at accepted
  split at accepted
  · contradiction
  simp only [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
  split at accepted
  · contradiction
  next sample sampled =>
    split at accepted
    · contradiction
    next draws _ =>
      simp only [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
      split at accepted
      · change some sample.transcript = some next at accepted
        have equal := Option.some.inj accepted
        rw [← equal]
        have response : ExtendsWithoutKeySwitch parent (bindResponses parent raw) :=
          babyBear_append_withoutKeySwitch parent (utf8 "mw linear responses") (responsesCodec.encode raw)
            (by decide +kernel) fits (by decide +kernel)
        exact response.trans (babyBearIndex_accepted_withoutKeySwitch (bindResponses parent raw)
          NativeGoldPcsColumns.label domain count world sample (by decide +kernel) sampled)
      · contradiction

open NativeBabyBearSingleOpening in
open NativeBabyBearColumnChecks (RawQuery QueryPair contextInput) in
open NativeBrakedownParameters (Geometry) in
open NativeBabyBearColumnAuthentication (Column) in
open NativeTranscript (utf8) in
open NativeRootExtensionMentions (ExtendsWithoutKeySwitch) in
/-- Each successful helper extends the same framed parent and retains its
trusted profile, including through the single-field receipt and index reply. -/
theorem babyBearSingleOpening_withoutKeySwitch (parameters : BatchParameters) (fuel : ℕ)
    (query : RawQuery) (claim : Row) (raw : Responses) (parent : Transcript)
    (root : Digest) (columns : List Column) (world : World) (next : Transcript)
    (queryFits : (queryBytes root query claim).length < TranscriptFrame.lengthLimit)
    (responseFits : (responsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (accepted : (run (verifyFromParametersTranscript parameters fuel query claim raw parent root columns) world).run.1 = some next) :
    ExtendsWithoutKeySwitch parent next := by
  unfold verifyFromParametersTranscript at accepted
  split at accepted
  · split at accepted
    · contradiction
    next g built =>
      split at accepted
      · split at accepted
        · contradiction
        next checked parsed =>
          simp only [run, OracleProgram.run_bind, ObservationReplay.hash, ObservationReplay.run_bind, WriterT.run_mk] at accepted
          let context := InputIndexedOracle.sha512 world (contextInput parameters)
          let bound := bindQuery parent context root query claim
          split at accepted
          · contradiction
          next state collected finished =>
            have fieldExtends := babyBearPrime_finished_withoutKeySwitch world fuel bound
              NativeBabyBearSingleFieldInput.label g.randomCount state collected (by decide +kernel) finished
            have contextExt := babyBear_append_withoutKeySwitch parent (utf8 "mw brakedown row-code v2")
              (List.ofFn context) (by decide +kernel)
              (by rw [List.length_ofFn]; decide +kernel) (by decide +kernel)
            have queryExt := babyBear_append_withoutKeySwitch
              (NativeTranscript.appendBytes parent (utf8 "mw brakedown row-code v2") (List.ofFn context))
              (utf8 "mw commitment and query") (queryBytes root query claim)
              (by decide +kernel) queryFits (by decide +kernel)
            exact ((contextExt.trans queryExt).trans fieldExtends).trans
              (babyBearSingleResponses_withoutKeySwitch g _ _ _ checked claim raw _ collected _ _ root columns world next responseFits accepted)
      · contradiction
  · contradiction

open NativeBabyBearSingleOpening in
open NativeBabyBearColumnChecks (RawQuery QueryPair contextInput) in
open NativeBrakedownParameters (Geometry) in
open NativeBabyBearColumnAuthentication (Column) in
open NativeTranscript (utf8) in
open NativeRootExtensionMentions (ExtendsWithoutKeySwitch) in
theorem babyBearHelperLoop_withoutKeySwitch (parameters : BatchParameters) (fuel : ℕ) (query : RawQuery)
    (items : List HelperOpening) (parent : Transcript) (world : World) (next : Transcript)
    (fits : ∀ item ∈ items, (queryBytes item.root query item.claim).length < TranscriptFrame.lengthLimit ∧
      (responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit)
    (accepted : (run (verifyHelperLoop parameters fuel query items parent) world).run.1 = some next) :
    ExtendsWithoutKeySwitch parent next := by
  induction items generalizing parent with
  | nil =>
    change some parent = some next at accepted
    cases Option.some.inj accepted
    exact ExtendsWithoutKeySwitch.refl _
  | cons item rest ih =>
    let first := verifyFromParametersTranscript parameters fuel query item.claim item.responses parent item.root item.columns
    change (run (OracleProgram.bind first fun result =>
      match result with
      | none => .pure none
      | some current => verifyHelperLoop parameters fuel query rest current) world).run.1 = some next at accepted
    rw [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
    cases result : (run first world).run.1 with
    | none =>
      rw [result] at accepted
      change none = some next at accepted
      contradiction
    | some current =>
      rw [result] at accepted
      obtain ⟨queryFit, responseFit⟩ := fits item List.mem_cons_self
      have extended := babyBearSingleOpening_withoutKeySwitch parameters fuel query item.claim item.responses
        parent item.root item.columns world current queryFit responseFit result
      exact extended.trans (ih current (fun part member => fits part (List.mem_cons_of_mem _ member)) accepted)

open NativeBabyBearSingleOpening in
open NativeBabyBearColumnChecks (RawQuery) in
open NativeBabyBearColumnAuthentication (Row Column) in
open NativeRootExtensionMentions (ExtendsWithoutKeySwitch) in
theorem verifySharedHelpers_withoutKeySwitch (parameters : BatchParameters) (fuel : ℕ) (query : RawQuery)
    (repetitions : List ℕ) (roots : List Digest) (claims : List Row)
    (openings : List (Responses × List Column)) (parent : Transcript) (world : World) (next : Transcript)
    (fits : ∀ items, checkedHelperItems repetitions roots claims openings = some items →
      ∀ item ∈ items, (queryBytes item.root query item.claim).length < TranscriptFrame.lengthLimit ∧
        (responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit)
    (accepted : (run (verifySharedHelpers parameters fuel query repetitions roots claims openings parent) world).run.1 =
      some next) :
    ExtendsWithoutKeySwitch parent next := by
  unfold verifySharedHelpers at accepted
  split at accepted
  · change none = some next at accepted
    contradiction
  next items decoded =>
    exact babyBearHelperLoop_withoutKeySwitch parameters fuel query items parent world next (fits items decoded) accepted


end
end FormalProof4FHE.HasteBoots.NativeBabyBearOpeningLineage
