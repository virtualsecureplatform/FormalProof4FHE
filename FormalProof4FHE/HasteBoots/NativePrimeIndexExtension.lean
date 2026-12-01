module

public import FormalProof4FHE.HasteBoots.NativeTranscriptFraming
public import FormalProof4FHE.HasteBoots.NativePrimeRequest
public import FormalProof4FHE.HasteBoots.NativeFieldReceipt
public import FormalProof4FHE.HasteBoots.NativeIndexRequest
import all Init.Data.String.Defs
@[expose] public section

/-! Prime-field collection, rejection/resumption receipts and successful atomic index sampling retain valid append-only transcript ancestry. Native index byte-count gates supply the response-size bound. -/
namespace FormalProof4FHE.HasteBoots.NativePrimeIndexExtension
open NativeTranscript (Transcript utf8)
open NativeUsizeMessage (Usize)
open InputIndexedOracle (Input World)
open OracleProgram (run)
open NativeTranscriptExtension (Extends StatusExtends)
noncomputable section

theorem prime_prepare (state : Transcript) (kind : TypedFieldRequest.Kind) :
    Extends state (NativePrimeRequest.prepare state kind) := by
  apply (NativeTranscriptExtension.typed_prepare state kind).trans
  apply NativeTranscriptExtension.absorb _ 1 (utf8 "field challenge kind") (utf8 "prime vector")
  unfold TranscriptFrame.Valid
  decide +kernel

theorem prime_status (p fuel : ℕ) (state : Transcript) (kind : TypedFieldRequest.Kind) (label : Input) (count : Usize)
    (world : World) (labelFits : label.length < TranscriptFrame.lengthLimit) :
    StatusExtends state (run (NativePrimeRequest.request p fuel state kind label count) world).run.1 := by
  rw [NativePrimeRequest.request_eq_collector]
  exact NativeTranscriptExtension.StatusExtends.trans (prime_prepare state kind)
    (NativeTranscriptExtension.request_status p fuel (NativePrimeRequest.prepare state kind) label count.val world labelFits)

theorem prime_finished (p fuel : ℕ) (state : Transcript) (kind : TypedFieldRequest.Kind) (label : Input) (count : Usize)
    (world : World) (labelFits : label.length < TranscriptFrame.lengthLimit) (collected : NativeFieldVector.State) (next : Transcript)
    (finished : (run (NativePrimeRequest.request p fuel state kind label count) world).run.1 = .finished collected next) :
    Extends state next := by
  have preserved := prime_status p fuel state kind label count world labelFits
  rw [finished] at preserved
  exact preserved.2

theorem index_prepare (state : Transcript) (domain : Usize) : Extends state (NativeIndexRequest.prepare state domain) := by
  apply NativeTranscriptExtension.absorb state 1 (utf8 "index domain") _
  constructor
  · change (utf8 "index domain").length < TranscriptFrame.lengthLimit
    decide +kernel
  · rw [TranscriptFrame.littleEndian_length]
    decide +kernel

theorem index_accepted (state : Transcript) (label : Input) (domain count : Usize) (world : World)
    (result : NativeIndexRequest.Result) (labelFits : label.length < TranscriptFrame.lengthLimit)
    (accepted : (run (NativeIndexRequest.request state label domain count) world).run.1 = some result) :
    Extends state result.transcript := by
  have valid := NativeIndexRequest.accepted_check state label domain count world result accepted
  have countFits : count.val*8 < TranscriptFrame.lengthLimit := by
    change count.val*8 < 256^8
    exact (NativeIndexRequest.check_iff domain count).mp valid |>.2
  rw [NativeIndexRequest.run_request state label domain count world valid] at accepted
  have same := Option.some.inj accepted
  subst result
  exact (index_prepare state domain).trans (NativeTranscriptFraming.challenge_bytes _ label _ world labelFits countFits)
open NativeTranscriptFraming (AvoidingExtension)

theorem prime_finished_avoiding (marker : TranscriptFrame.Frame) (p fuel : ℕ) (state : Transcript)
    (kind : TypedFieldRequest.Kind) (label : Input) (count : Usize) (world : World)
    (labelFits : label.length < TranscriptFrame.lengthLimit)
    (typedLabel : marker.label ≠ utf8 "typed request kind") (primeLabel : marker.label ≠ utf8 "field challenge kind")
    (header : marker.kind ≠ 4) (receipt : marker.kind ≠ 5)
    (collected : NativeFieldVector.State) (next : Transcript)
    (finished : (run (NativePrimeRequest.request p fuel state kind label count) world).run.1 = .finished collected next) :
    AvoidingExtension marker state next := by
  rw [NativePrimeRequest.request_eq_collector] at finished
  obtain ⟨_, executed, nextAt, _⟩ := NativeFieldReceipt.finished_origin p fuel count.val
    (NativePrimeRequest.prepare state kind) label world collected next finished
  let phase := (NativeTranscript.beginField (NativePrimeRequest.prepare state kind) label p count.val).run.1
  have same := NativeTranscriptExtension.execute_fields p fuel (NativeFieldVector.initial phase count.val) world
  have collectedAt : (NativeFieldVector.execute p fuel (NativeFieldVector.initial phase count.val) world).1 = collected :=
    congrArg Prod.fst executed
  rw [collectedAt] at same
  have typed : AvoidingExtension marker state (TypedFieldRequest.prepare state kind) :=
    AvoidingExtension.absorb marker _ ⟨1, utf8 "typed request kind", TypedFieldRequest.kindBytes kind⟩
      ⟨by change (utf8 "typed request kind").length < _; decide +kernel, by cases kind <;> decide +kernel⟩
      (fun equal => typedLabel (congrArg (·.label) equal))
  have prime : AvoidingExtension marker (TypedFieldRequest.prepare state kind) (NativePrimeRequest.prepare state kind) :=
    AvoidingExtension.absorb marker _ ⟨1, utf8 "field challenge kind", utf8 "prime vector"⟩
      (by unfold TranscriptFrame.Valid; decide +kernel) (fun equal => primeLabel (congrArg (·.label) equal))
  have pending : AvoidingExtension marker (NativePrimeRequest.prepare state kind) phase.pending :=
    AvoidingExtension.beginField marker _ label p count.val labelFits header
  have done := AvoidingExtension.finishField marker collected.phase world (same.2.symm ▸ labelFits) receipt
  rw [same.1, ← nextAt] at done
  exact typed.trans (prime.trans (pending.trans done))

theorem index_accepted_avoiding (marker : TranscriptFrame.Frame) (state : Transcript) (label : Input)
    (domain count : Usize) (world : World) (result : NativeIndexRequest.Result)
    (labelFits : label.length < TranscriptFrame.lengthLimit) (domainLabel : marker.label ≠ utf8 "index domain")
    (header : marker.kind ≠ 2) (receipt : marker.kind ≠ 3)
    (accepted : (run (NativeIndexRequest.request state label domain count) world).run.1 = some result) :
    AvoidingExtension marker state result.transcript := by
  have valid := NativeIndexRequest.accepted_check state label domain count world result accepted
  have countFits : count.val * 8 < TranscriptFrame.lengthLimit := (NativeIndexRequest.check_iff domain count).mp valid |>.2
  rw [NativeIndexRequest.run_request state label domain count world valid] at accepted
  have same := Option.some.inj accepted
  subst result
  have prepared : AvoidingExtension marker state (NativeIndexRequest.prepare state domain) :=
    AvoidingExtension.absorb marker _ ⟨1, utf8 "index domain", TranscriptFrame.littleEndian 8 domain.val⟩
      ⟨by change (utf8 "index domain").length < _; decide +kernel,
        by rw [TranscriptFrame.littleEndian_length]; decide +kernel⟩
      (fun equal => domainLabel (congrArg (·.label) equal))
  exact prepared.trans (AvoidingExtension.challenge_bytes marker _ label _ world labelFits countFits header receipt)
end
end FormalProof4FHE.HasteBoots.NativePrimeIndexExtension
