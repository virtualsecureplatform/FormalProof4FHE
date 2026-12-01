module
public import FormalProof4FHE.HasteBoots.SingleOpeningChallengeLink
public import FormalProof4FHE.HasteBoots.NativeFieldObservationScope
@[expose] public section

/-! A parsed column nonce strictly extends its recovered field input.
Actual native field collection therefore cannot expose any byte of that
column stream, including when collecting rejects or suspended prefixes. -/
namespace FormalProof4FHE.HasteBoots.SingleOpeningChallengeScope
open InputIndexedOracle (Input World)
open SingleOpeningChallengeLink (View)
open NativeRootMessage (Digest)
open TranscriptFrame (Frame encodeMany)

private theorem encodeMany_append (first later : List Frame) :
    encodeMany (first++later) = encodeMany first ++ encodeMany later := by
  induction first with
  | nil => rfl
  | cons frame rest ih => simp only [List.cons_append,encodeMany,ih,List.append_assoc]

/-- Separation follows from complete encoded input lengths, not a hash
collision assumption or correctness of the quoted receipt. -/
theorem field_shorter (input : Input) (view : View)
    (parsed : SingleOpeningChallengeLink.parse input = some view) (profile : Digest) :
    (view.field.phase profile).pending.input.length < input.length := by
  have linked := SingleOpeningChallengeLink.parse_sound input view parsed profile
  have column := SingleOpeningColumnInputView.parse_sound input view.column linked.1 profile
  rw [linked.2.2.1,← column.1]
  simp only [NativePrequeryIndexLaw.requestInput,NativeIndexInputView.View.request,
    NativeIndexRequest.prepare,NativeTranscript.appendBytes,NativeTranscript.absorb,
    linked.2.2.2.1,encodeMany_append,encodeMany,List.length_append,List.length_nil,
    TranscriptFrame.encode_length]
  omega

theorem field_ne_column (input : Input) (view : View)
    (parsed : SingleOpeningChallengeLink.parse input = some view) (profile : Digest) :
    (view.field.phase profile).pending.input ≠ input := by
  intro equal
  have strict := field_shorter input view parsed profile
  rw [equal] at strict
  exact (Nat.lt_irrefl _) strict

/-- The old log can contain arbitrary hashes and partial queries under
other inputs. Only the recovered field stream is added by collection. -/
theorem unseen_after_collect (input : Input) (view : View)
    (parsed : SingleOpeningChallengeLink.parse input = some view) (profile : Digest)
    (fuel : ℕ) (world : World) (before : List NativeTranscript.Observation)
    (unseen : CausalStreamExposure.seen before input = false) :
    CausalStreamExposure.seen (before ++ (NativeFieldVector.execute NativeFields.goldilocksModulus fuel
      (NativeFieldVector.initial (view.field.phase profile) view.field.count.val) world).2) input = false :=
  NativeFieldObservationScope.unseen_after_collect _ _ _ _ _ _ unseen (field_ne_column input view parsed profile)
/-- The recovered field input cannot parse as any index key. This applies
across two different openings and does not require the receipt to be valid. -/
theorem field_not_index (input : Input) (view : View)
    (parsed : SingleOpeningChallengeLink.parse input = some view) (profile : Digest) :
    NativeIndexInputView.parse (view.field.phase profile).pending.input = none := by
  obtain ⟨column, _, read⟩ := Option.bind_eq_some_iff.mp parsed
  have field := (SingleOpeningChallengeLink.readColumn_sound column view read).2.2.1
  have facts := SingleOpeningFieldInputView.parse_sound _ view.field field profile
  rw [SingleOpeningFieldInputView.phase_input]
  let before := view.field.before ++
    [SingleOpeningFieldInputView.contextFrame view.field.data, SingleOpeningFieldInputView.openingFrame view.field.data,
      SingleOpeningFieldInputView.typedFrame, SingleOpeningFieldInputView.primeFrame]
  let last := SingleOpeningFieldInputView.fieldFrame view.field.count
  have frames : view.field.frames = before ++ [last] := by
    simp [before, last, SingleOpeningFieldInputView.View.frames, List.append_assoc]
  rw [frames]
  exact NativeIndexInputView.parse_none_of_last_kind before last (by rw [← frames]; exact facts.2.2)
    (by change (4 : Fin 9) ≠ 2; decide)

open OracleProgram (Program run bind)

def openingReads (profile : Digest) (fuel : ℕ) (view : View) :
    Program (NativeFieldVector.State × Option NativeIndexRequest.Result) :=
  bind (NativeFieldVector.collect NativeFields.goldilocksModulus fuel
    (NativeFieldVector.initial (view.field.phase profile) view.field.count.val)) fun state =>
    bind (NativeIndexRequest.request (view.column.index.request profile).transcript view.column.index.label
      view.column.index.domain view.column.index.count) fun draw => .pure (state, draw)

theorem opening_reads_result (profile : Digest) (fuel : ℕ) (view : View) (world : World) :
    (run (openingReads profile fuel view) world).run.1 =
      ((NativeFieldVector.execute NativeFields.goldilocksModulus fuel
        (NativeFieldVector.initial (view.field.phase profile) view.field.count.val) world).1,
      (run (NativeIndexRequest.request (view.column.index.request profile).transcript view.column.index.label
        view.column.index.domain view.column.index.count) world).run.1) := by
  simp only [openingReads, OracleProgram.run_bind, ObservationReplay.run_bind, NativeFieldVector.run_collect,
    run, CanonicalTranscriptSampler.run_pure]

theorem opening_reads_log (profile : Digest) (fuel : ℕ) (view : View) (world : World) :
    (run (openingReads profile fuel view) world).run.2 =
      (NativeFieldVector.execute NativeFields.goldilocksModulus fuel
        (NativeFieldVector.initial (view.field.phase profile) view.field.count.val) world).2 ++
      (run (NativeIndexRequest.request (view.column.index.request profile).transcript view.column.index.label
        view.column.index.domain view.column.index.count) world).run.2 := by
  simp only [openingReads, OracleProgram.run_bind, ObservationReplay.run_bind, NativeFieldVector.run_collect,
    run, CanonicalTranscriptSampler.run_pure, List.append_nil]

/-- Replaying the first opening's two input streams adds no observations
of a distinct, parsed second column key. -/
theorem opening_reads_unseen (first second : Input) (left right : View)
    (firstParsed : SingleOpeningChallengeLink.parse first = some left)
    (secondParsed : SingleOpeningChallengeLink.parse second = some right)
    (distinct : first ≠ second) (profile : Digest) (fuel : ℕ) (world : World) :
    CausalStreamExposure.seen (run (openingReads profile fuel left) world).run.2 second = false := by
  have rightColumn := (SingleOpeningChallengeLink.parse_sound second right secondParsed profile).1
  obtain ⟨_, rightIndex, _⟩ := Option.bind_eq_some_iff.mp rightColumn
  have apart : (left.field.phase profile).pending.input ≠ second := by
    intro same
    have absent := field_not_index first left firstParsed profile
    rw [same, rightIndex] at absent
    contradiction
  have field := NativeFieldObservationScope.other_unseen NativeFields.goldilocksModulus fuel
    (NativeFieldVector.initial (left.field.phase profile) left.field.count.val) world second apart
  have leftColumn := (SingleOpeningChallengeLink.parse_sound first left firstParsed profile).1
  have request := SingleOpeningColumnInputView.parse_sound first left.column leftColumn profile
  have key : NativeTranscript.requestInput
      (NativeIndexRequest.prepare (left.column.index.request profile).transcript left.column.index.domain)
      left.column.index.label (left.column.index.count.val * 8) = first := request.1
  rw [opening_reads_log]
  simp only [CausalStreamExposure.seen, List.any_append]
  change ((CausalStreamExposure.seen _ second) || (CausalStreamExposure.seen _ second)) = false
  rw [field, NativeIndexRequest.run_request _ _ _ _ _ request.2.1]
  simp [CausalStreamExposure.seen, CausalStreamExposure.touches, key, distinct]

end FormalProof4FHE.HasteBoots.SingleOpeningChallengeScope
