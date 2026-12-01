module

public import FormalProof4FHE.HasteBoots.NativeRootExtensionMentions

public import FormalProof4FHE.HasteBoots.NativeBabyBearLookupPrelude
public import FormalProof4FHE.HasteBoots.NativeChildParentFraming
public import FormalProof4FHE.HasteBoots.NativeForkAncestry
import all Init.Data.String.Defs

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeBabyBearLookupChild

open NativeFields (babyBearModulus)
open NativeFieldWire (BabyExtension)
open NativeBabyBearColumnAuthentication (Row rowCodec)
open NativeBabyBearLookupPrelude (Request)
open NativeBabyBearScalarBatch (Proof extensionCodec)
open NativeBabyBearLookupProjection (OpeningInputs)
open NativeSharedLookupChild (groupedLabel flatLabel childLabel childContext terminalLabel)
open NativeRootMessage (Digest)
open NativeUsizeMessage (Usize)
open NativeTranscript (Transcript)
open InputIndexedOracle (Input World)
open OracleProgram (Program bind run)

noncomputable section

def grouped (requests : NativePrefixCodec.Vector Request) : Input :=
  (NativePrefixCodec.vector rowCodec).encode
    ⟨requests.val.map Request.multiplicities, by simpa only [List.length_map] using requests.property⟩

def multiplicities (requests : NativePrefixCodec.Vector Request) :=
  requests.val.flatMap (fun request => request.multiplicities.val)

def prepareParent (parent : Transcript) (requests : NativePrefixCodec.Vector Request)
    (fits : (multiplicities requests).length < 2 ^ 64) : Transcript :=
  NativeTranscript.appendBytes (NativeTranscript.appendBytes parent groupedLabel (grouped requests))
    flatLabel (rowCodec.encode ⟨multiplicities requests, fits⟩)

def terminalBytes (sources : NativePrefixCodec.Vector Row) (helpers : NativePrefixCodec.Vector BabyExtension) : Input :=
  (NativePrefixCodec.vector rowCodec).encode sources ++ (NativePrefixCodec.vector extensionCodec).encode helpers

structure Parameters where
  dimension : Usize
  helperPadding : ℕ
  sourcePadding : ℕ
  sourceVariables : ℕ
  helperFits : (6 + helperPadding) * (6 + helperPadding) < 2 ^ 64
  sourceFits : (6 + sourcePadding) * (6 + sourcePadding) < 2 ^ 64
  lookupFuel : ℕ
  equalityFuel : ℕ
  scalarFuel : ℕ

structure Data where
  requests : NativePrefixCodec.Vector Request
  flatFits : (multiplicities requests).length < 2 ^ 64
  roots : NativePrefixCodec.Vector Digest
  sourceValues : NativePrefixCodec.Vector Row
  helperValues : NativePrefixCodec.Vector BabyExtension
  proof : Proof

structure Finished (params : Parameters) where
  parent : Transcript
  inputs : OpeningInputs (6 + params.sourcePadding)

def afterChild (params : Parameters) (data : Data) (parent : Transcript)
    (child : TypedTranscriptChild.Child) : Program (Option (Finished params)) :=
  match child.bytes, child.binding with
  | some bytes, some binding =>
    bind (NativeBabyBearLookupPrelude.prepareOpeningInputs params.dimension data.requests data.roots
      params.lookupFuel params.equalityFuel params.scalarFuel bytes data.proof
      params.helperPadding params.sourcePadding params.sourceVariables params.helperFits params.sourceFits
      data.helperValues.val data.sourceValues.val) fun computed =>
      match computed with
      | none => .pure none
      | some (terminal, inputs) =>
        let terminalBytes := NativeTranscript.appendBytes terminal.transcript terminalLabel
          (terminalBytes data.sourceValues data.helperValues)
        bind (TypedTranscriptChild.finish (some parent) ⟨some terminalBytes, some binding⟩) fun result =>
          match result.outcome with
          | .error _ => .pure none
          | .ok () => .pure (result.parent.map fun returned => ⟨returned, inputs⟩)
  | _, _ => .pure none

/-- Bind the BabyBear multiplicities, fork the classical extension child,
and append its digest only after the checked reciprocal terminal guard. -/
def program (params : Parameters) (data : Data) (parent : Transcript) : Program (Option (Finished params)) :=
  bind (TypedTranscriptChild.forkCore babyBearModulus 6 31 (prepareParent parent data.requests data.flatFits)
    childLabel childContext) fun (retained, child) =>
      afterChild params data retained child

theorem prepareParent_extends (parent : Transcript) (data : Data)
    (groupFits : (grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (rowCodec.encode ⟨multiplicities data.requests, data.flatFits⟩).length <
      TranscriptFrame.lengthLimit) :
    NativeTranscriptExtension.Extends parent (prepareParent parent data.requests data.flatFits) :=
  (NativeTranscriptExtension.absorb parent 1 groupedLabel _
    ⟨by change groupedLabel.length < _; decide +kernel, groupFits⟩).trans
    (NativeTranscriptExtension.absorb _ 1 flatLabel _
      ⟨by change flatLabel.length < _; decide +kernel, flatFits⟩)

private theorem afterChild_extends (params : Parameters) (data : Data) (parent bytes : Transcript)
    (binding : TypedTranscriptChild.Binding) (world : World) (finished : Finished params)
    (labelFits : binding.label.length < TranscriptFrame.lengthLimit)
    (accepted : (run (afterChild params data parent ⟨some bytes, some binding⟩) world).run.1 = some finished) :
    NativeTranscriptExtension.Extends parent finished.parent := by
  simp only [afterChild, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
  split at accepted
  · contradiction
  next terminal inputs _ =>
    simp only [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
    split at accepted
    · contradiction
    next success =>
      obtain ⟨returned, present, same⟩ := Option.map_eq_some_iff.mp accepted
      cases same
      exact NativeChildParentFraming.finish_parent world parent _ binding returned success present labelFits

/-- The parent returned to opening verification extends its original
input by the multiplicity messages, actual fork, and accepted child digest. -/
theorem program_extends (params : Parameters) (data : Data) (parent : Transcript)
    (world : World) (finished : Finished params)
    (groupFits : (grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (rowCodec.encode ⟨multiplicities data.requests, data.flatFits⟩).length <
      TranscriptFrame.lengthLimit)
    (accepted : (run (program params data parent) world).run.1 = some finished) :
    NativeTranscriptExtension.Extends parent finished.parent := by
  simp only [program, OracleProgram.run_bind, ObservationReplay.run_bind, TypedTranscriptChild.run_forkCore] at accepted
  let prepared := prepareParent parent data.requests data.flatFits
  let seeded := (NativeTranscript.forkChild world prepared childLabel childContext).run.1
  let checkpoint := (NativeTranscript.checkpoint world seeded.1).run.1
  let child := (TypedTranscriptChild.identityExecute babyBearModulus 6 31 world seeded.2).1
  change (run (afterChild params data seeded.1 ⟨some child, some ⟨seeded.1.profile, checkpoint, childLabel⟩⟩)
    world).run.1 = some finished at accepted
  exact ((prepareParent_extends parent data groupFits flatFits).trans
    (NativeChildParentFraming.fork_parent world prepared childLabel childContext
      (by decide +kernel) (by decide +kernel))).trans
      (afterChild_extends params data seeded.1 child _ world finished
        (by change childLabel.length < _; decide +kernel) accepted)

open NativeRootExtensionMentions (ExtendsWithoutKeySwitch)
open NativeTranscriptFraming (AvoidingExtension)
open NativeTranscript (utf8)

private theorem fork_withoutKeySwitch (world : World) (parent : Transcript) :
    ExtendsWithoutKeySwitch parent (NativeTranscript.forkChild world parent childLabel childContext).run.1.1 := by
  apply ExtendsWithoutKeySwitch.of_avoiding
    (NativeChildParentFraming.fork_parent world parent childLabel childContext (by decide +kernel) (by decide +kernel))
  intro message
  let marker : TranscriptFrame.Frame := ⟨1, NativeBabyBearKeySwitchBinding.label, message⟩
  have fork := AvoidingExtension.absorb marker parent ⟨6, childLabel, childContext⟩
    (by unfold TranscriptFrame.Valid; decide +kernel)
    (fun same => (by decide : (1 : Fin 9) ≠ 6) (congrArg TranscriptFrame.Frame.kind same))
  exact fork.trans (AvoidingExtension.challenge_bytes marker _ (utf8 "classical child seed") 64 world
    (by decide +kernel) (by decide +kernel)
    (by change (1 : Fin 9) ≠ 2; decide) (by change (1 : Fin 9) ≠ 3; decide))

private theorem afterChild_withoutKeySwitch (params : Parameters) (data : Data) (parent bytes : Transcript)
    (binding : TypedTranscriptChild.Binding) (world : World) (finished : Finished params)
    (labelFits : binding.label.length < TranscriptFrame.lengthLimit)
    (accepted : (run (afterChild params data parent ⟨some bytes, some binding⟩) world).run.1 = some finished) :
    ExtendsWithoutKeySwitch parent finished.parent := by
  simp only [afterChild, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
  split at accepted
  · contradiction
  next terminal inputs _ =>
    simp only [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
    split at accepted
    · contradiction
    next success =>
      obtain ⟨returned, present, same⟩ := Option.map_eq_some_iff.mp accepted
      cases same
      let child := NativeTranscript.appendBytes terminal.transcript terminalLabel
        (terminalBytes data.sourceValues data.helperValues)
      rw [TypedTranscriptChild.run_finish] at success present
      obtain ⟨parentProfile, childProfile, checkpoint⟩ :=
        (TypedTranscriptChild.finish_accepts_iff world parent child binding).mp success
      rw [TypedTranscriptChild.finish_success world parent child binding parentProfile childProfile checkpoint] at present
      rw [← Option.some.inj present]
      apply ExtendsWithoutKeySwitch.absorb parent ⟨7, binding.label, _⟩
      · exact ⟨labelFits, by
          change (InputIndexedOracle.bytes world _ 0 64).length < _
          rw [InputIndexedOracle.bytes_length]
          decide +kernel⟩
      · exact fun same => (by decide : (7 : Fin 9) ≠ 1) same.1

/-- The accepted lookup child only extends its retained parent with
multiplicities, the fork, and the child fingerprint. -/
theorem program_withoutKeySwitch (params : Parameters) (data : Data) (parent : Transcript)
    (world : World) (finished : Finished params)
    (groupFits : (grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (rowCodec.encode ⟨multiplicities data.requests, data.flatFits⟩).length <
      TranscriptFrame.lengthLimit)
    (accepted : (run (program params data parent) world).run.1 = some finished) :
    ExtendsWithoutKeySwitch parent finished.parent := by
  simp only [program, OracleProgram.run_bind, ObservationReplay.run_bind, TypedTranscriptChild.run_forkCore] at accepted
  let prepared := prepareParent parent data.requests data.flatFits
  let seeded := (NativeTranscript.forkChild world prepared childLabel childContext).run.1
  let checkpoint := (NativeTranscript.checkpoint world seeded.1).run.1
  let child := (TypedTranscriptChild.identityExecute babyBearModulus 6 31 world seeded.2).1
  change (run (afterChild params data seeded.1 ⟨some child, some ⟨seeded.1.profile, checkpoint, childLabel⟩⟩)
    world).run.1 = some finished at accepted
  have groupedExt := ExtendsWithoutKeySwitch.absorb parent ⟨1, groupedLabel, grouped data.requests⟩
    ⟨by change groupedLabel.length < _; decide +kernel, groupFits⟩
    (fun eq => (by decide +kernel : groupedLabel ≠ NativeBabyBearKeySwitchBinding.label) eq.2)
  have flatExt := ExtendsWithoutKeySwitch.absorb
    (NativeTranscript.appendBytes parent groupedLabel (grouped data.requests))
    ⟨1, flatLabel, rowCodec.encode ⟨multiplicities data.requests, data.flatFits⟩⟩
    ⟨by change flatLabel.length < _; decide +kernel, flatFits⟩
    (fun eq => (by decide +kernel : flatLabel ≠ NativeBabyBearKeySwitchBinding.label) eq.2)
  exact ((groupedExt.trans flatExt).trans (fork_withoutKeySwitch world prepared)).trans
    (afterChild_withoutKeySwitch params data seeded.1 child _ world finished
      (by change childLabel.length < _; decide +kernel) accepted)

open NativeTranscript (Observation utf8)
open NativeTranscriptFraming (Framed)
open NativeFinalColumnWork (IndexKeyBound index_key_bound_bind index_key_bound_pure)

private theorem checkpoint_parse_none (parent : Transcript) (framed : Framed parent) :
    NativeIndexInputView.parse (NativeTranscript.absorb parent 8 (utf8 "parent checkpoint") []).input = none := by
  obtain ⟨frames, encoded, valid⟩ := framed
  let last : TranscriptFrame.Frame := ⟨8, utf8 "parent checkpoint", []⟩
  change NativeIndexInputView.parse (parent.input ++ TranscriptFrame.encode last) = none
  rw [encoded, ← show TranscriptFrame.encodeMany (frames ++ [last]) =
    TranscriptFrame.encodeMany frames ++ TranscriptFrame.encode last from by
      simp only [SingleOpeningExposure.encodeMany_append, TranscriptFrame.encodeMany, List.append_nil]]
  apply NativeIndexInputView.parse_none_of_last_kind
  · intro entry member
    rcases List.mem_append.mp member with earlier | recent
    · exact valid entry earlier
    · cases List.mem_singleton.mp recent
      constructor <;> decide +kernel
  · decide +kernel

private theorem request_non_domain_parse_none (parent : Transcript) (frames : List TranscriptFrame.Frame)
    (encoded : parent.input = TranscriptFrame.encodeMany frames)
    (last : TranscriptFrame.Frame) (validLast : TranscriptFrame.Valid last)
    (valid : ∀ entry ∈ frames, TranscriptFrame.Valid entry)
    (apart : last.kind ≠ 1 ∨ last.label ≠ utf8 "index domain")
    (label : Input) (labelFits : label.length < TranscriptFrame.lengthLimit) :
    NativeIndexInputView.parse (NativeTranscript.requestInput
      ⟨parent.input ++ TranscriptFrame.encode last, parent.profile⟩ label 64) = none := by
  let request : TranscriptFrame.Frame := ⟨2, label, TranscriptFrame.littleEndian 8 64⟩
  have requestValid : TranscriptFrame.Valid request := by
    refine ⟨labelFits, ?_⟩
    change (TranscriptFrame.littleEndian 8 64).length < _
    rw [TranscriptFrame.littleEndian_length]
    decide +kernel
  have allValid : ∀ entry ∈ frames ++ [last, request], TranscriptFrame.Valid entry := by
    intro entry member
    rcases List.mem_append.mp member with earlier | recent
    · exact valid entry earlier
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at recent
      rcases recent with rfl | rfl
      · exact validLast
      · exact requestValid
  change NativeIndexInputView.parse
    (parent.input ++ TranscriptFrame.encode last ++ TranscriptFrame.encode request) = none
  rw [encoded, ← show TranscriptFrame.encodeMany (frames ++ [last, request]) =
    TranscriptFrame.encodeMany frames ++ TranscriptFrame.encode last ++ TranscriptFrame.encode request by
      simp only [SingleOpeningExposure.encodeMany_append, TranscriptFrame.encodeMany, List.append_nil, List.append_assoc]]
  rw [NativeIndexInputView.parse, TranscriptFrame.decodeAll_encodeMany _ allValid, Option.bind_some, List.reverse_append]
  change NativeIndexInputView.readFrames (request :: last :: frames.reverse) = none
  rcases apart with different | different
  · simp [NativeIndexInputView.readFrames, different]
  · simp [NativeIndexInputView.readFrames, different]

/-- The fork reads only the seed, checkpoint and empty field receipt. -/
theorem fork_index_free (parent : Transcript) (world : World) (framed : Framed parent) :
    IndexKeyBound (TypedTranscriptChild.forkCore babyBearModulus 6 31 parent childLabel childContext) world 0 := by
  let seeded := (NativeTranscript.forkChild world parent childLabel childContext).run.1
  let seedKey := NativeTranscript.requestInput (NativeTranscript.absorb parent 6 childLabel childContext)
    (utf8 "classical child seed") 64
  let checkpoint := (NativeTranscript.absorb seeded.1 8 (utf8 "parent checkpoint") []).input
  have seedClean : NativeIndexInputView.parse seedKey = none := by
    obtain ⟨frames, encoded, valid⟩ := framed
    exact request_non_domain_parse_none parent frames encoded ⟨6, childLabel, childContext⟩
      (by constructor <;> decide +kernel) valid (Or.inl (by decide +kernel)) _ (by decide +kernel)
  have checkpointClean : NativeIndexInputView.parse checkpoint = none :=
    checkpoint_parse_none seeded.1 (NativeTranscriptFraming.of_extension framed
      (NativeChildParentFraming.fork_parent world parent childLabel childContext (by decide +kernel) (by decide +kernel)))
  refine ⟨∅, by simp, ?_⟩
  intro key offset raw parsed observed
  rw [TypedTranscriptChild.run_forkCore] at observed
  change Observation.output key offset raw ∈
    (NativeTranscript.query world seedKey 64).run.2 ++ (NativeTranscript.query world checkpoint 64).run.2 ++
      ([.start _] ++ (NativeTranscript.query world (utf8 "HasteBoots consumed field bytes v1") 64).run.2) at observed
  simp only [NativeTranscript.query, WriterT.run_mk, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false, reduceCtorEq, false_or] at observed
  rcases observed with seed | checkpointRead | receipt
  · rw [(Observation.output.inj seed).1, seedClean] at parsed
    contradiction
  · rw [(Observation.output.inj checkpointRead).1, checkpointClean] at parsed
    contradiction
  · rw [(Observation.output.inj receipt).1, ← List.append_nil (utf8 "HasteBoots consumed field bytes v1"),
      NativeIndexInputView.receipt_parse_none] at parsed
    contradiction

open ClosedByteMachineBabyBearFieldWork (OpeningKeyBudget decodeOpeningFieldRequest decodeOpeningFieldRequest_short_absorb decodeOpeningFieldRequest_receipt) in
theorem fork_openingKeyBudget (profile : Digest) (parent : Transcript) (world : World) (framed : Framed parent) :
    OpeningKeyBudget profile (TypedTranscriptChild.forkCore babyBearModulus 6 31 parent childLabel childContext) world 0 := by
  let seeded := (NativeTranscript.forkChild world parent childLabel childContext).run.1
  let seedKey := NativeTranscript.requestInput (NativeTranscript.absorb parent 6 childLabel childContext)
    (utf8 "classical child seed") 64
  let checkpoint := (NativeTranscript.absorb seeded.1 8 (utf8 "parent checkpoint") []).input
  have seedClean : decodeOpeningFieldRequest profile seedKey = none := by
    exact decodeOpeningFieldRequest_short_absorb profile _ (NativeTranscriptFraming.of_extension framed
      (NativeTranscriptExtension.absorb parent 6 childLabel childContext (by constructor <;> decide +kernel)))
      ⟨2, utf8 "classical child seed", TranscriptFrame.littleEndian 8 64⟩
      ⟨by decide +kernel, by
        change (TranscriptFrame.littleEndian 8 64).length < _
        rw [TranscriptFrame.littleEndian_length]
        decide +kernel⟩
      (by
        change (TranscriptFrame.littleEndian 8 64).length ≤ 16
        rw [TranscriptFrame.littleEndian_length]
        decide +kernel)
  have checkpointClean : decodeOpeningFieldRequest profile checkpoint = none :=
    decodeOpeningFieldRequest_short_absorb profile seeded.1 (NativeTranscriptFraming.of_extension framed
      (NativeChildParentFraming.fork_parent world parent childLabel childContext (by decide +kernel) (by decide +kernel)))
      ⟨8, utf8 "parent checkpoint", []⟩ (by constructor <;> decide +kernel) (by decide +kernel)
  refine ⟨∅, by simp, ?_⟩
  intro request offset raw parsed _ observed
  rw [TypedTranscriptChild.run_forkCore] at observed
  change Observation.output request.key offset raw ∈
    (NativeTranscript.query world seedKey 64).run.2 ++ (NativeTranscript.query world checkpoint 64).run.2 ++
      ([.start _] ++ (NativeTranscript.query world (utf8 "HasteBoots consumed field bytes v1") 64).run.2) at observed
  simp only [NativeTranscript.query, WriterT.run_mk, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false, reduceCtorEq, false_or] at observed
  rcases observed with seed | checkpointRead | receipt
  · rw [(Observation.output.inj seed).1, seedClean] at parsed
    contradiction
  · rw [(Observation.output.inj checkpointRead).1, checkpointClean] at parsed
    contradiction
  · rw [show request.key = NativeReceiptPrefixView.key [] from
      (Observation.output.inj receipt).1.trans (List.append_nil _).symm,
      decodeOpeningFieldRequest_receipt] at parsed
    contradiction

theorem fork_child_framed (parent : Transcript) (world : World) :
    let child := (NativeTranscript.forkChild world parent childLabel childContext).run.1.2
    Framed (TypedTranscriptChild.identityExecute babyBearModulus 6 31 world child).1 := by
  let base := NativeTranscript.absorb parent 6 childLabel childContext
  let result := (NativeTranscript.challengeBytes world base (utf8 "classical child seed") 64).run.1
  let child := NativeTranscript.new (utf8 "HasteBoots framed SHAKE256 child v1") result.2.profile
  have baseFramed : Framed child := NativeTranscriptFraming.new _ _ (by decide +kernel)
  have labelBound := NativeTranscriptExtension.absorb child 1 (utf8 "child label") childLabel
    (by constructor <;> decide +kernel)
  have contextBound := NativeTranscriptExtension.absorb (NativeTranscript.appendBytes child (utf8 "child label") childLabel) 1 (utf8 "child context") childContext
    (by constructor <;> decide +kernel)
  have seedFits : result.1.length < TranscriptFrame.lengthLimit := by
    change (NativeTranscript.challengeBytes world base (utf8 "classical child seed") 64).run.1.1.length < _
    rw [NativeTranscript.challenge_length]
    decide +kernel
  have seeded := NativeTranscriptFraming.of_extension baseFramed
    (labelBound.trans (contextBound.trans (NativeTranscriptExtension.absorb _ 1 (utf8 "parent seed") result.1
      ⟨by change (utf8 "parent seed").length < _; decide +kernel, seedFits⟩)))
  let forked := (NativeTranscript.forkChild world parent childLabel childContext).run.1.2
  change Framed forked at seeded
  have identity := (NativeTranscriptExtension.extension_prepare forked 6 31 (by decide +kernel)).trans
    (NativeTranscriptExtension.beginField _ (utf8 "typed extension identity") babyBearModulus 0 (by decide +kernel))
  exact NativeTranscriptFraming.of_extension seeded
    (identity.trans (NativeTranscriptExtension.finishField _ world (by change (utf8 "typed extension identity").length < _; decide +kernel)))

theorem finish_index_free (parent child : Transcript) (binding : TypedTranscriptChild.Binding) (world : World)
    (parentFramed : Framed parent) (frames : List TranscriptFrame.Frame)
    (encoded : child.input = TranscriptFrame.encodeMany frames)
    (valid : ∀ entry ∈ frames, TranscriptFrame.Valid entry)
    (terminal : Input) (terminalFits : terminal.length < TranscriptFrame.lengthLimit) :
    IndexKeyBound (TypedTranscriptChild.finish (some parent)
      ⟨some (NativeTranscript.appendBytes child terminalLabel terminal), some binding⟩) world 0 := by
  let terminalChild := NativeTranscript.appendBytes child terminalLabel terminal
  let checkpoint := (NativeTranscript.absorb parent 8 (utf8 "parent checkpoint") []).input
  let finishKey := NativeTranscript.requestInput terminalChild (utf8 "classical child finish") 64
  have checkpointClean : NativeIndexInputView.parse checkpoint = none := checkpoint_parse_none parent parentFramed
  have finishClean : NativeIndexInputView.parse finishKey = none :=
    request_non_domain_parse_none child frames encoded ⟨1, terminalLabel, terminal⟩
      ⟨by change terminalLabel.length < _; decide +kernel, terminalFits⟩ valid
      (Or.inr (by change terminalLabel ≠ utf8 "index domain"; decide +kernel)) _ (by decide +kernel)
  refine ⟨∅, by simp, ?_⟩
  intro key offset raw parsed observed
  have queryKey (requested : Input)
      (seen : Observation.output key offset raw ∈ (NativeTranscript.query world requested 64).run.2) :
      key = requested := by
    simp only [NativeTranscript.query, WriterT.run_mk, List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with impossible | output
    · cases impossible
    · exact (Observation.output.inj output).1
  rw [TypedTranscriptChild.run_finish] at observed
  simp only [TypedTranscriptChild.finishExecute] at observed
  split at observed
  · split at observed
    · split at observed
      · simp only [List.mem_append] at observed
        rcases observed with earlier | later
        · rw [queryKey checkpoint earlier, checkpointClean] at parsed
          contradiction
        · rw [queryKey finishKey later, finishClean] at parsed
          contradiction
      · rw [queryKey checkpoint observed, checkpointClean] at parsed
        contradiction
    · cases observed
  · cases observed

open ClosedByteMachineBabyBearFieldWork (OpeningKeyBudget decodeOpeningFieldRequest decodeOpeningFieldRequest_short_absorb decodeOpeningFieldRequest_receipt) in
theorem finish_openingKeyBudget (profile : Digest) (parent child : Transcript) (binding : TypedTranscriptChild.Binding) (world : World)
    (parentFramed : Framed parent) (frames : List TranscriptFrame.Frame)
    (encoded : child.input = TranscriptFrame.encodeMany frames)
    (valid : ∀ entry ∈ frames, TranscriptFrame.Valid entry)
    (terminal : Input) (terminalFits : terminal.length < TranscriptFrame.lengthLimit) :
    OpeningKeyBudget profile (TypedTranscriptChild.finish (some parent)
      ⟨some (NativeTranscript.appendBytes child terminalLabel terminal), some binding⟩) world 0 := by
  let terminalChild := NativeTranscript.appendBytes child terminalLabel terminal
  let checkpoint := (NativeTranscript.absorb parent 8 (utf8 "parent checkpoint") []).input
  let finishKey := NativeTranscript.requestInput terminalChild (utf8 "classical child finish") 64
  have checkpointClean : decodeOpeningFieldRequest profile checkpoint = none :=
    decodeOpeningFieldRequest_short_absorb profile parent parentFramed
      ⟨8, utf8 "parent checkpoint", []⟩ (by constructor <;> decide +kernel) (by decide +kernel)
  have finishClean : decodeOpeningFieldRequest profile finishKey = none :=
    decodeOpeningFieldRequest_short_absorb profile terminalChild
      (NativeTranscriptFraming.of_extension ⟨frames, encoded, valid⟩
        (NativeTranscriptExtension.absorb child 1 terminalLabel terminal
          ⟨by change terminalLabel.length < _; decide +kernel, terminalFits⟩))
      ⟨2, utf8 "classical child finish", TranscriptFrame.littleEndian 8 64⟩
      ⟨by decide +kernel, by
        change (TranscriptFrame.littleEndian 8 64).length < _
        rw [TranscriptFrame.littleEndian_length]
        decide +kernel⟩
      (by
        change (TranscriptFrame.littleEndian 8 64).length ≤ 16
        rw [TranscriptFrame.littleEndian_length]
        decide +kernel)
  refine ⟨∅, by simp, ?_⟩
  intro request offset raw parsed _ observed
  have queryKey (requested : Input)
      (seen : Observation.output request.key offset raw ∈ (NativeTranscript.query world requested 64).run.2) :
      request.key = requested := by
    simp only [NativeTranscript.query, WriterT.run_mk, List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with impossible | output
    · cases impossible
    · exact (Observation.output.inj output).1
  rw [TypedTranscriptChild.run_finish] at observed
  simp only [TypedTranscriptChild.finishExecute] at observed
  split at observed
  · split at observed
    · split at observed
      · simp only [List.mem_append] at observed
        rcases observed with earlier | later
        · rw [queryKey checkpoint earlier, checkpointClean] at parsed
          contradiction
        · rw [queryKey finishKey later, finishClean] at parsed
          contradiction
      · rw [queryKey checkpoint observed, checkpointClean] at parsed
        contradiction
    · cases observed
  · cases observed

theorem terminal_framed_of_preflight (params : Parameters) (data : Data) (bytes : Transcript) (world : World)
    (childFramed : Framed bytes)
    (rootsFit : (NativeRootMessage.encode data.roots.val data.roots.property).length < TranscriptFrame.lengthLimit)
    (statementFits : ∀ ready,
      (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
        params.equalityFuel bytes) world).run.1 = some ready →
      (NativeBabyBearScalarBatch.statementBytes ready.statement).length < TranscriptFrame.lengthLimit)
    (roundFits : ∀ ready,
      (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
        params.equalityFuel bytes) world).run.1 = some ready →
      NativeBabyBearScalarBatch.preflight ready.statement data.proof = true →
      ∀ index messages, NativeBabyBearScalarBatch.roundMessages index data.proof = some messages →
        (NativeBabyBearScalarBatch.roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (terminal : NativeBabyBearScalarBatch.Terminal) (inputs : OpeningInputs (6 + params.sourcePadding))
    (accepted : (run (NativeBabyBearLookupPrelude.prepareOpeningInputs params.dimension data.requests data.roots
      params.lookupFuel params.equalityFuel params.scalarFuel bytes data.proof
      params.helperPadding params.sourcePadding params.sourceVariables params.helperFits params.sourceFits
      data.helperValues.val data.sourceValues.val) world).run.1 = some (terminal, inputs)) :
    Framed terminal.transcript := by
  simp only [NativeBabyBearLookupPrelude.prepareOpeningInputs, OracleProgram.run_bind, ObservationReplay.run_bind]
    at accepted
  cases prepared : (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots
      params.lookupFuel params.equalityFuel bytes) world).run.1 with
  | none => rw [prepared] at accepted; contradiction
  | some ready =>
    rw [prepared, Option.elim_some] at accepted
    simp only [NativeBabyBearLookupTerminal.prepareOpeningInputs, OracleProgram.run_bind, ObservationReplay.run_bind,
      OracleProgram.run, CanonicalTranscriptSampler.run_pure] at accepted
    obtain ⟨found, verified, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp accepted
    cases Option.some.inj same
    exact NativeTranscriptFraming.of_extension childFramed
      ((NativeBabyBearLookupPrelude.prepare_extends params.dimension data.requests data.roots params.lookupFuel
        params.equalityFuel bytes world ready rootsFit prepared).trans
        (NativeBabyBearScalarMeaning.verify_extends_of_preflight ready.statement data.proof params.scalarFuel ready.transcript
          world terminal (statementFits ready prepared) (roundFits ready prepared) verified))

theorem terminal_framed (params : Parameters) (data : Data) (bytes : Transcript) (world : World)
    (childFramed : Framed bytes)
    (rootsFit : (NativeRootMessage.encode data.roots.val data.roots.property).length < TranscriptFrame.lengthLimit)
    (statementFits : ∀ ready,
      (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
        params.equalityFuel bytes) world).run.1 = some ready →
      (NativeBabyBearScalarBatch.statementBytes ready.statement).length < TranscriptFrame.lengthLimit)
    (roundFits : ∀ index messages, NativeBabyBearScalarBatch.roundMessages index data.proof = some messages →
      (NativeBabyBearScalarBatch.roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (terminal : NativeBabyBearScalarBatch.Terminal) (inputs : OpeningInputs (6 + params.sourcePadding))
    (accepted : (run (NativeBabyBearLookupPrelude.prepareOpeningInputs params.dimension data.requests data.roots
      params.lookupFuel params.equalityFuel params.scalarFuel bytes data.proof
      params.helperPadding params.sourcePadding params.sourceVariables params.helperFits params.sourceFits
      data.helperValues.val data.sourceValues.val) world).run.1 = some (terminal, inputs)) :
    Framed terminal.transcript :=
  terminal_framed_of_preflight params data bytes world childFramed rootsFit statementFits
    (fun _ _ _ => roundFits) terminal inputs accepted

/-- The algebra child contributes zero index keys when its native frames fit. -/
theorem afterChild_index_free (params : Parameters) (data : Data) (parent bytes : Transcript)
    (binding : TypedTranscriptChild.Binding) (world : World)
    (parentFramed : Framed parent) (childFramed : Framed bytes)
    (rootsFit : (NativeRootMessage.encode data.roots.val data.roots.property).length < TranscriptFrame.lengthLimit)
    (statementFits : ∀ ready,
      (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
        params.equalityFuel bytes) world).run.1 = some ready →
      (NativeBabyBearScalarBatch.statementBytes ready.statement).length < TranscriptFrame.lengthLimit)
    (roundFits : ∀ index messages, NativeBabyBearScalarBatch.roundMessages index data.proof = some messages →
      (NativeBabyBearScalarBatch.roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (terminalFits : (terminalBytes data.sourceValues data.helperValues).length < TranscriptFrame.lengthLimit) :
    IndexKeyBound (afterChild params data parent ⟨some bytes, some binding⟩) world 0 := by
  unfold afterChild
  dsimp only
  let prepare := NativeBabyBearLookupPrelude.prepareOpeningInputs params.dimension data.requests data.roots
    params.lookupFuel params.equalityFuel params.scalarFuel bytes data.proof
    params.helperPadding params.sourcePadding params.sourceVariables params.helperFits params.sourceFits
    data.helperValues.val data.sourceValues.val
  apply index_key_bound_bind prepare _ world 0 0
    (NativeBabyBearLookupPrelude.prepareOpeningInputs_index_free params.dimension data.requests data.roots
      params.lookupFuel params.equalityFuel params.scalarFuel bytes data.proof
      params.helperPadding params.sourcePadding params.sourceVariables params.helperFits params.sourceFits
      data.helperValues.val data.sourceValues.val world childFramed rootsFit statementFits roundFits)
  cases prepared : (run prepare world).run.1 with
  | none => exact index_key_bound_pure _ _ _
  | some result =>
    rcases result with ⟨terminal, inputs⟩
    obtain ⟨frames, encoded, valid⟩ := terminal_framed params data bytes world childFramed rootsFit statementFits roundFits terminal inputs prepared
    apply index_key_bound_bind _ _ world 0 0
      (finish_index_free parent terminal.transcript binding world parentFramed frames encoded valid _ terminalFits)
    split <;> exact index_key_bound_pure _ _ _

def forkedBytes (data : Data) (parent : Transcript) (world : World) : Transcript :=
  let prepared := prepareParent parent data.requests data.flatFits
  let seed := (NativeTranscript.forkChild world prepared childLabel childContext).run.1.2
  (TypedTranscriptChild.identityExecute babyBearModulus 6 31 world seed).1

def forkSeedInput (data : Data) (parent : Transcript) : Input :=
  NativeForkAncestry.seedInput (prepareParent parent data.requests data.flatFits) childLabel childContext

/-- The algebra child's actual fork is visible in its ambient observation log. -/
theorem forkSeed_logged (params : Parameters) (data : Data) (parent : Transcript) (world : World) :
    NativeTranscript.Observation.output (forkSeedInput data parent) 0
        (InputIndexedOracle.bytes world (forkSeedInput data parent) 0 64) ∈
      (run (program params data parent) world).run.2 := by
  let prepared := prepareParent parent data.requests data.flatFits
  have logged := NativeForkAncestry.fork_read world prepared childLabel childContext
  rw [NativeTranscriptProgram.run_forkChild] at logged
  simp only [program, OracleProgram.run_bind, ObservationReplay.run_bind, TypedTranscriptChild.run_forkCore,
    TypedTranscriptChild.forkCoreExecute]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ logged))

theorem forkedBytes_header (data : Data) (parent : Transcript) (world : World) :
    NativeChildSeedView.HasHeader (forkedBytes data parent world) parent.profile childLabel childContext
      (InputIndexedOracle.block world (forkSeedInput data parent) 0 64) := by
  let prepared := prepareParent parent data.requests data.flatFits
  let base := (NativeTranscript.forkChild world prepared childLabel childContext).run.1.2
  have header := NativeChildSeedView.forkChild_header world prepared childLabel childContext
    (by decide +kernel) (by decide +kernel)
  have begin := (NativeTranscriptExtension.extension_prepare base 6 31 (by decide +kernel)).trans
    (NativeTranscriptExtension.beginField _ (NativeTranscript.utf8 "typed extension identity") babyBearModulus 0
      (by decide +kernel))
  have retained := begin.trans (NativeTranscriptExtension.finishField _ world
    (by change (NativeTranscript.utf8 "typed extension identity").length < _; decide +kernel))
  exact retained.header header

open NativeBabyBearScalarBatch (Terminal) in
theorem scalar_round_descends (params : Parameters) (data : Data) (world : World)
    (ready : NativeBabyBearLookupPrelude.Ready) (round : ℕ) (before : Terminal)
    (index : Usize) (messages : NativePrefixCodec.Vector NativeBabyBearScalarBatch.Message)
    (statementFits : (NativeBabyBearScalarBatch.statementBytes ready.statement).length < TranscriptFrame.lengthLimit)
    (roundFits : ∀ i packet, NativeBabyBearScalarBatch.roundMessages i data.proof = some packet →
      (NativeBabyBearScalarBatch.roundBytes i packet).length < TranscriptFrame.lengthLimit)
    (prefixAccepted : (run (NativeBabyBearScalarBatch.verifyRounds data.proof params.scalarFuel round 0
      ⟨[], ready.statement.claims.val.map NativeFieldWire.babyExtensionValue,
        NativeTranscript.appendBytes ready.transcript NativeScalarBatchWire.statementLabel
          (NativeBabyBearScalarBatch.statementBytes ready.statement)⟩) world).run.1 = some before)
    (packet : NativeBabyBearScalarBatch.roundMessages index data.proof = some messages) :
    NativeTranscriptExtension.Extends ready.transcript
      (NativeBabyBearScalarKey.phase before.transcript (index, messages)).pending := by
  let target := (NativeBabyBearScalarKey.phase before.transcript (index, messages)).pending
  let bound := NativeTranscript.appendBytes before.transcript NativeScalarBatchWire.roundLabel
    (NativeBabyBearScalarBatch.roundBytes index messages)
  have statement := NativeTranscriptExtension.absorb ready.transcript 1 NativeScalarBatchWire.statementLabel
    (NativeBabyBearScalarBatch.statementBytes ready.statement)
    ⟨by change NativeScalarBatchWire.statementLabel.length < _; decide +kernel, statementFits⟩
  have prefixExt := NativeBabyBearScalarMeaning.verifyRounds_extends data.proof params.scalarFuel round 0 _ before
    world roundFits prefixAccepted
  have packetExt : NativeTranscriptExtension.Extends before.transcript bound :=
    NativeTranscriptExtension.absorb before.transcript 1 NativeScalarBatchWire.roundLabel _
      ⟨by change NativeScalarBatchWire.roundLabel.length < _; decide +kernel, roundFits index messages packet⟩
  have scalarExt : NativeTranscriptExtension.Extends bound target :=
    (NativeTranscriptExtension.scalar_begin babyBearModulus 6 31 bound NativeScalarBatchWire.challengeLabel
      (by decide +kernel) (by decide +kernel)).1
  exact statement.trans (prefixExt.trans (packetExt.trans scalarExt))

open NativeBabyBearScalarBatch (Terminal) in
/-- The actual scalar request after a successful prefix quotes the fork seed
and every helper commitment bound by the accepted prelude. -/
theorem scalar_round_ancestry (params : Parameters) (data : Data) (parent : Transcript) (world : World)
    (ready : NativeBabyBearLookupPrelude.Ready) (round : ℕ) (before : Terminal)
    (index : Usize) (messages : NativePrefixCodec.Vector NativeBabyBearScalarBatch.Message)
    (rootsFit : (NativeRootMessage.encode data.roots.val data.roots.property).length < TranscriptFrame.lengthLimit)
    (statementFits : (NativeBabyBearScalarBatch.statementBytes ready.statement).length < TranscriptFrame.lengthLimit)
    (roundFits : ∀ i packet, NativeBabyBearScalarBatch.roundMessages i data.proof = some packet →
      (NativeBabyBearScalarBatch.roundBytes i packet).length < TranscriptFrame.lengthLimit)
    (prepared : (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots
      params.lookupFuel params.equalityFuel (forkedBytes data parent world)) world).run.1 = some ready)
    (prefixAccepted : (run (NativeBabyBearScalarBatch.verifyRounds data.proof params.scalarFuel round 0
      ⟨[], ready.statement.claims.val.map NativeFieldWire.babyExtensionValue,
        NativeTranscript.appendBytes ready.transcript NativeScalarBatchWire.statementLabel
          (NativeBabyBearScalarBatch.statementBytes ready.statement)⟩) world).run.1 = some before)
    (packet : NativeBabyBearScalarBatch.roundMessages index data.proof = some messages) :
    let key := (NativeBabyBearScalarKey.phase before.transcript (index, messages)).pending.input
    NativeChildSeedView.quote key = some (InputIndexedOracle.block world (forkSeedInput data parent) 0 64) ∧
      ∀ root ∈ data.roots.val, root ∈ NativeParentLedger.roots key := by
  let bytes := forkedBytes data parent world
  let target := (NativeBabyBearScalarKey.phase before.transcript (index, messages)).pending
  have descended := scalar_round_descends params data world ready round before index messages
    statementFits roundFits prefixAccepted packet
  have prelude := NativeBabyBearLookupPrelude.prepare_extends params.dimension data.requests data.roots
    params.lookupFuel params.equalityFuel bytes world ready rootsFit prepared
  refine ⟨((prelude.trans descended).header (forkedBytes_header data parent world)).quote, ?_⟩
  exact NativeBabyBearLookupPrelude.prepare_roots_in_extension params.dimension data.requests data.roots
    params.lookupFuel params.equalityFuel bytes world ready target
    (fork_child_framed (prepareParent parent data.requests data.flatFits) world) rootsFit prepared descended

/-- A root reached through the quoted seed has a checkpoint determined
before the scalar read returns. The recorded checkpoint survives the rest
of the execution, including the opening schedule. -/
theorem checkpoint_of_scalar_ancestry {A : Type} (ambient : Program A) (world : World)
    (dummy : Digest) (key seed : Input) (root : NativeCanonicalLookupWire.Source)
    (first : ProgramFirstStreamRead.First ambient world key)
    (safe : ¬ SeedQuoteOrder.Bad OracleProgramMachine.step ambient world)
    (quoted : NativeChildSeedView.quote key = some (InputIndexedOracle.block world seed 0 64))
    (fact : NativeSeedAncestry.Fact) (index : ℕ)
    (ancestry : NativeSeedAncestry.Realized world (run ambient world).run.2 seed index fact)
    (member : root ∈ NativeSeedAncestry.Keys key fact) :
    let enc := NativeBabyBearColumnAuthentication.encoding
    let before := (OracleProgram.runPrefix first.position ambient world).run.2
    ∃ log : MerkleTreeExtractor.QueryLog Input Digest,
      (∀ offset bytes, bytes ≠ [] → ∀ after (height : NativeMerkleShapeFamily.Height),
        ⟨(root.1, height), ⟨root.2, log⟩⟩ ∈
          (NativeRootFamilyHistory.reconstruct enc dummy
            (before ++ .output key offset bytes :: after)).2.checkpoints.checkpoints) ∧
      ∀ height : NativeMerkleShapeFamily.Height, ⟨(root.1, height), ⟨root.2, log⟩⟩ ∈
        (NativeRootFamilyHistory.reconstruct enc dummy (run ambient world).run.2).2.checkpoints.checkpoints := by
  obtain ⟨fuel, completed⟩ := OracleProgramMachine.complete ambient world
  have logs := congrArg Prod.snd completed
  have positive : InputIndexedOracle.bytes world key first.offset first.count ≠ [] := by
    apply List.length_pos_iff.mp
    rw [InputIndexedOracle.bytes_length]
    exact first.positive
  have realized : NativeSeedAncestry.Realized world
      (run (OracleMachine.take OracleProgramMachine.step fuel ambient) world).run.2 seed index fact := by
    rw [logs]
    exact ancestry
  have resolves := realized.before_read_resolves OracleProgramMachine.step fuel ambient world safe first.position
    key first.offset _ positive (by rw [logs]; exact first.outputAt) quoted root member
  let before := (OracleProgram.runPrefix first.position ambient world).run.2
  let enc := NativeBabyBearColumnAuthentication.encoding
  have resolved : root ∈ NativeParentLedger.resolve (NativeRootFamilyHistory.reconstruct enc dummy before).1.1
      (NativeRootFamilyHistory.reconstruct enc dummy before).1.2 key := by
    simpa only [logs, ← first.history, before, NativeRootFamilyHistory.reconstruct, NativeRootFamilyHistory.initial,
      NativeRootFamilyState.fold_parent] using resolves
  obtain ⟨log, checkpoint⟩ := NativeRootFamilyHistory.checkpoint_at_known_read enc dummy before key root resolved
  refine ⟨log, checkpoint, fun height => ?_⟩
  obtain ⟨inside, observed⟩ := List.getElem?_eq_some_iff.mp first.outputAt
  have split := List.take_append_drop first.position (run ambient world).run.2
  rw [List.drop_eq_getElem_cons inside, observed, ← first.history] at split
  rw [← split]
  exact checkpoint first.offset _ positive _ height

/-- A completed algebra child returns the opening inputs checked by its
actual terminal guard, using the jobs prepared by its own sampler. -/
theorem program_terminal_origin (params : Parameters) (data : Data) (parent : Transcript)
    (world : World) (finished : Finished params)
    (accepted : (run (program params data parent) world).run.1 = some finished) :
    ∃ (ready : NativeBabyBearLookupPrelude.Ready) (terminal : NativeBabyBearScalarBatch.Terminal),
      (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
        params.equalityFuel (forkedBytes data parent world)) world).run.1 = some ready ∧
      (run (NativeBabyBearScalarBatch.verify ready.statement data.proof params.scalarFuel ready.transcript)
        world).run.1 = some terminal ∧
      NativeBabyBearLookupTerminal.guardOpeningInputs params.helperPadding params.sourcePadding params.sourceVariables
        params.helperFits params.sourceFits ready.jobs data.helperValues.val data.sourceValues.val terminal =
        some finished.inputs ∧
      (run (NativeBabyBearScalarBatch.verify ready.statement data.proof params.scalarFuel ready.transcript)
        world).run.2.Sublist (run (program params data parent) world).run.2 ∧
      (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
        params.equalityFuel (forkedBytes data parent world)) world).run.2.Sublist
        (run (program params data parent) world).run.2 := by
  simp only [program, OracleProgram.run_bind, ObservationReplay.run_bind, TypedTranscriptChild.run_forkCore] at accepted
  let prepared := prepareParent parent data.requests data.flatFits
  let seeded := (NativeTranscript.forkChild world prepared childLabel childContext).run.1
  let checkpoint := (NativeTranscript.checkpoint world seeded.1).run.1
  let bytes := forkedBytes data parent world
  change (run (afterChild params data seeded.1 ⟨some bytes, some ⟨seeded.1.profile, checkpoint, childLabel⟩⟩)
    world).run.1 = some finished at accepted
  have origin : ∃ terminal, (run (NativeBabyBearLookupPrelude.prepareOpeningInputs params.dimension
      data.requests data.roots params.lookupFuel params.equalityFuel params.scalarFuel bytes data.proof
      params.helperPadding params.sourcePadding params.sourceVariables params.helperFits params.sourceFits
      data.helperValues.val data.sourceValues.val) world).run.1 = some (terminal, finished.inputs) := by
    simp only [afterChild, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
    split at accepted
    · contradiction
    next terminal inputs computed =>
      simp only [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
      split at accepted
      · contradiction
      · obtain ⟨returned, _, same⟩ := Option.map_eq_some_iff.mp accepted
        cases same
        exact ⟨terminal, computed⟩
  obtain ⟨terminal, computed⟩ := origin
  simp only [NativeBabyBearLookupPrelude.prepareOpeningInputs, OracleProgram.run_bind, ObservationReplay.run_bind]
    at computed
  cases ready : (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots
    params.lookupFuel params.equalityFuel bytes) world).run.1 with
  | none => rw [ready] at computed; contradiction
  | some prepared =>
    rw [ready, Option.elim_some] at computed
    simp only [NativeBabyBearLookupTerminal.prepareOpeningInputs, OracleProgram.run_bind, ObservationReplay.run_bind,
      OracleProgram.run, CanonicalTranscriptSampler.run_pure] at computed
    obtain ⟨found, verified, checked⟩ := Option.bind_eq_some_iff.mp computed
    obtain ⟨inputs, guarded, same⟩ := Option.bind_eq_some_iff.mp checked
    cases Option.some.inj same
    refine ⟨prepared, terminal, rfl, verified, guarded, ?_⟩
    constructor
    · simp only [program, OracleProgram.run_bind, ObservationReplay.run_bind, TypedTranscriptChild.run_forkCore]
      change List.Sublist _ (_ ++ (run (afterChild params data seeded.1
        ⟨some bytes, some ⟨seeded.1.profile, checkpoint, childLabel⟩⟩) world).run.2)
      apply List.Sublist.trans _ (List.sublist_append_right _ _)
      simp only [afterChild, OracleProgram.run_bind, ObservationReplay.run_bind]
      apply List.Sublist.trans _ (List.sublist_append_left _ _)
      simp only [NativeBabyBearLookupPrelude.prepareOpeningInputs, OracleProgram.run_bind, ObservationReplay.run_bind]
      rw [ready, Option.elim_some]
      apply List.Sublist.trans _ (List.sublist_append_right _ _)
      simp only [NativeBabyBearLookupTerminal.prepareOpeningInputs, OracleProgram.run_bind, ObservationReplay.run_bind]
      exact List.sublist_append_left _ _
    · simp only [program, OracleProgram.run_bind, ObservationReplay.run_bind, TypedTranscriptChild.run_forkCore]
      change List.Sublist _ (_ ++ (run (afterChild params data seeded.1
        ⟨some bytes, some ⟨seeded.1.profile, checkpoint, childLabel⟩⟩) world).run.2)
      apply List.Sublist.trans _ (List.sublist_append_right _ _)
      simp only [afterChild, OracleProgram.run_bind, ObservationReplay.run_bind]
      apply List.Sublist.trans _ (List.sublist_append_left _ _)
      simp only [NativeBabyBearLookupPrelude.prepareOpeningInputs, OracleProgram.run_bind, ObservationReplay.run_bind]
      exact List.sublist_append_left _ _

theorem program_index_free (params : Parameters) (data : Data) (parent : Transcript) (world : World)
    (framed : Framed parent)
    (groupFits : (grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (rowCodec.encode ⟨multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (rootsFit : (NativeRootMessage.encode data.roots.val data.roots.property).length < TranscriptFrame.lengthLimit)
    (statementFits : ∀ ready,
      (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
        params.equalityFuel (forkedBytes data parent world)) world).run.1 = some ready →
      (NativeBabyBearScalarBatch.statementBytes ready.statement).length < TranscriptFrame.lengthLimit)
    (roundFits : ∀ index messages, NativeBabyBearScalarBatch.roundMessages index data.proof = some messages →
      (NativeBabyBearScalarBatch.roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (terminalFits : (terminalBytes data.sourceValues data.helperValues).length < TranscriptFrame.lengthLimit) :
    IndexKeyBound (program params data parent) world 0 := by
  let prepared := prepareParent parent data.requests data.flatFits
  let seeded := (NativeTranscript.forkChild world prepared childLabel childContext).run.1
  let checkpoint := (NativeTranscript.checkpoint world seeded.1).run.1
  have preparedFramed := NativeTranscriptFraming.of_extension framed (prepareParent_extends parent data groupFits flatFits)
  have retainedFramed := NativeTranscriptFraming.of_extension preparedFramed
    (NativeChildParentFraming.fork_parent world prepared childLabel childContext (by decide +kernel) (by decide +kernel))
  unfold program
  apply index_key_bound_bind _ _ world 0 0 (fork_index_free prepared world preparedFramed)
  rw [TypedTranscriptChild.run_forkCore]
  change IndexKeyBound (afterChild params data seeded.1
      ⟨some (forkedBytes data parent world), some ⟨seeded.1.profile, checkpoint, childLabel⟩⟩) world 0
  exact afterChild_index_free params data seeded.1 _ _ world retainedFramed (fork_child_framed prepared world)
    rootsFit statementFits roundFits terminalFits

open ClosedByteMachineBabyBearFieldWork (OpeningKeyBudget)

theorem afterChild_openingKeyBudget (profile : Digest) (params : Parameters) (data : Data) (parent bytes : Transcript)
    (binding : TypedTranscriptChild.Binding) (world : World)
    (parentFramed : Framed parent) (childFramed : Framed bytes)
    (rootsFit : (NativeRootMessage.encode data.roots.val data.roots.property).length < TranscriptFrame.lengthLimit)
    (statementFits : ∀ ready,
      (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
        params.equalityFuel bytes) world).run.1 = some ready →
      (NativeBabyBearScalarBatch.statementBytes ready.statement).length < TranscriptFrame.lengthLimit)
    (roundFits : ∀ index messages, NativeBabyBearScalarBatch.roundMessages index data.proof = some messages →
      (NativeBabyBearScalarBatch.roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (terminalFits : (terminalBytes data.sourceValues data.helperValues).length < TranscriptFrame.lengthLimit) :
    OpeningKeyBudget profile (afterChild params data parent ⟨some bytes, some binding⟩) world 0 := by
  unfold afterChild
  dsimp only
  let prepare := NativeBabyBearLookupPrelude.prepareOpeningInputs params.dimension data.requests data.roots
    params.lookupFuel params.equalityFuel params.scalarFuel bytes data.proof
    params.helperPadding params.sourcePadding params.sourceVariables params.helperFits params.sourceFits
    data.helperValues.val data.sourceValues.val
  apply NativeBabyBearLookupPrelude.bind_zero_openingKeyBudget profile world prepare _
    (NativeBabyBearLookupPrelude.prepareOpeningInputs_openingKeyBudget profile params.dimension data.requests data.roots
      params.lookupFuel params.equalityFuel params.scalarFuel bytes data.proof
      params.helperPadding params.sourcePadding params.sourceVariables params.helperFits params.sourceFits
      data.helperValues.val data.sourceValues.val world childFramed rootsFit statementFits roundFits)
  cases prepared : (run prepare world).run.1 with
  | none => exact OpeningKeyBudget.pure profile _ _ _
  | some result =>
    rcases result with ⟨terminal, inputs⟩
    obtain ⟨frames, encoded, valid⟩ := terminal_framed params data bytes world childFramed rootsFit statementFits roundFits terminal inputs prepared
    apply NativeBabyBearLookupPrelude.bind_zero_openingKeyBudget profile world _ _
      (finish_openingKeyBudget profile parent terminal.transcript binding world parentFramed frames encoded valid _ terminalFits)
    split <;> exact OpeningKeyBudget.pure profile _ _ _

theorem program_openingKeyBudget (profile : Digest) (params : Parameters) (data : Data) (parent : Transcript) (world : World)
    (framed : Framed parent)
    (groupFits : (grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (rowCodec.encode ⟨multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (rootsFit : (NativeRootMessage.encode data.roots.val data.roots.property).length < TranscriptFrame.lengthLimit)
    (statementFits : ∀ ready,
      (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
        params.equalityFuel (forkedBytes data parent world)) world).run.1 = some ready →
      (NativeBabyBearScalarBatch.statementBytes ready.statement).length < TranscriptFrame.lengthLimit)
    (roundFits : ∀ index messages, NativeBabyBearScalarBatch.roundMessages index data.proof = some messages →
      (NativeBabyBearScalarBatch.roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (terminalFits : (terminalBytes data.sourceValues data.helperValues).length < TranscriptFrame.lengthLimit) :
    OpeningKeyBudget profile (program params data parent) world 0 := by
  let prepared := prepareParent parent data.requests data.flatFits
  let seeded := (NativeTranscript.forkChild world prepared childLabel childContext).run.1
  let checkpoint := (NativeTranscript.checkpoint world seeded.1).run.1
  have preparedFramed := NativeTranscriptFraming.of_extension framed (prepareParent_extends parent data groupFits flatFits)
  have retainedFramed := NativeTranscriptFraming.of_extension preparedFramed
    (NativeChildParentFraming.fork_parent world prepared childLabel childContext (by decide +kernel) (by decide +kernel))
  unfold program
  apply NativeBabyBearLookupPrelude.bind_zero_openingKeyBudget profile world _ _ (fork_openingKeyBudget profile prepared world preparedFramed)
  rw [TypedTranscriptChild.run_forkCore]
  change OpeningKeyBudget profile (afterChild params data seeded.1
      ⟨some (forkedBytes data parent world), some ⟨seeded.1.profile, checkpoint, childLabel⟩⟩) world 0
  exact afterChild_openingKeyBudget profile params data seeded.1 _ _ world retainedFramed (fork_child_framed prepared world)
    rootsFit statementFits roundFits terminalFits

def wireRequest (request : Request) : Option NativeLookupRequestWire.Request :=
  if fits : request.table.length < 2 ^ 64 ∧ request.repetitions < 2 ^ 64 ∧ request.sourceSlots.length < 2 ^ 64 then
    some ⟨⟨request.logicalLength,
      ⟨request.table.map NativeBabyBearBatchRoot.wireRow, by simpa only [List.length_map] using fits.1⟩,
      ⟨request.repetitions, fits.2.1⟩⟩, ⟨request.sourceSlots, fits.2.2⟩⟩
  else none

def wireRequests (requests : NativePrefixCodec.Vector Request) :
    Option (NativePrefixCodec.Vector NativeLookupRequestWire.Request) := do
  let encoded ← requests.val.mapM wireRequest
  if fits : encoded.length < 2 ^ 64 then some ⟨encoded, fits⟩ else none

/-- A successful algebra child hands its derived queries to the native
helper and deferred source opening stages. Used slots are derived from the
same requests used by the algebra child. -/
def verify (params : Parameters) (data : Data) (state : NativeDeferredOpeningBatch.State)
    (helper : NativeBabyBearColumnChecks.BatchParameters) (helperFuel : ℕ)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List NativeBabyBearColumnAuthentication.Column))
    (parameters : ℕ → NativeBabyBearColumnChecks.BatchParameters) (sourceFuel : ℕ)
    (openings : List NativeBabyBearBatchTranscript.SourceOpening) : Program (Option Transcript) :=
  match wireRequests data.requests with
  | none => .pure none
  | some requests => bind (program params data state.parent) fun result => result.elim (.pure none) fun finished =>
    NativeBabyBearBatchTranscript.verifySharedLookupOpenings helper helperFuel finished.inputs.helperQuery
      (data.requests.val.map Request.repetitions) data.roots.val finished.inputs.helperClaims helpers
      { state with parent := finished.parent } parameters sourceFuel requests finished.inputs.source.query
      data.sourceValues openings

theorem verify_batchIndexKeyBudget_min (params : Parameters) (data : Data) (state : NativeDeferredOpeningBatch.State)
    (helper : NativeBabyBearColumnChecks.BatchParameters) (helperFuel : ℕ)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List NativeBabyBearColumnAuthentication.Column))
    (parameters : ℕ → NativeBabyBearColumnChecks.BatchParameters) (sourceFuel : ℕ)
    (openings : List NativeBabyBearBatchTranscript.SourceOpening) (world : World)
    (framed : Framed state.parent)
    (groupFits : (grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (rowCodec.encode ⟨multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (algebra : IndexKeyBound (program params data state.parent) world 0)
    (openingFits : ∀ requests finished,
      wireRequests data.requests = some requests →
      (run (program params data state.parent) world).run.1 = some finished →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems (data.requests.val.map Request.repetitions)
        data.roots.val finished.inputs.helperClaims helpers = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root finished.inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      NativeBabyBearBatchTranscript.LookupClaimFramesFit finished.inputs.source.query data.sourceValues ∧
      (∀ parent after,
        (run (NativeBabyBearBatchTranscript.collectSourceClaims { state with parent := parent } parameters
          requests finished.inputs.source.query data.sourceValues) world).run.1 = some after →
        NativeBabyBearBatchTranscript.SourceFramesFit after.state openings)) :
    NativeBabyBearBatchIndexKey.KeyBudget (verify params data state helper helperFuel helpers parameters sourceFuel openings)
      world (min openings.length state.sources.val.length) := by
  unfold verify
  split
  · exact NativeBabyBearBatchIndexKey.KeyBudget.pure none world _
  next requests encoded =>
    have head : NativeBabyBearBatchIndexKey.KeyBudget (program params data state.parent) world 0 := by
      obtain ⟨keys, size, covered⟩ := algebra
      refine ⟨keys, size, ?_⟩
      intro key quote offset bytes parsed _ observed
      obtain ⟨index, decoded, _⟩ := Option.bind_eq_some_iff.mp parsed
      exact covered key offset bytes (by simp [decoded]) observed
    rw [← Nat.zero_add (min openings.length state.sources.val.length)]
    apply NativeBabyBearBatchIndexKey.KeyBudget.bind _ _ world 0 (min openings.length state.sources.val.length) head
    cases executed : (run (program params data state.parent) world).run.1 with
    | none => exact NativeBabyBearBatchIndexKey.KeyBudget.pure none world _
    | some finished =>
      obtain ⟨helpersFit, sourcesFit, batchFits⟩ := openingFits requests finished encoded executed
      have frames := NativeTranscriptFraming.of_extension framed
        (program_extends params data state.parent world finished groupFits flatFits executed)
      exact NativeBabyBearBatchTranscript.sharedLookupOpenings_batchIndexKeyBudget_min helper helperFuel
        finished.inputs.helperQuery (data.requests.val.map Request.repetitions) data.roots.val
        finished.inputs.helperClaims helpers helpersFit { state with parent := finished.parent } parameters
        sourceFuel requests finished.inputs.source.query data.sourceValues openings sourcesFit frames world batchFits

open ClosedByteMachineBabyBearFieldWork (roleGeometry roleRate) in
theorem verify_openingKeyBudget (params : Parameters) (data : Data) (state : NativeDeferredOpeningBatch.State)
    (helper : NativeBabyBearColumnChecks.BatchParameters) (helperFuel : ℕ)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List NativeBabyBearColumnAuthentication.Column))
    (parameters : ℕ → NativeBabyBearColumnChecks.BatchParameters) (sourceFuel : ℕ)
    (openings : List NativeBabyBearBatchTranscript.SourceOpening) (world : World)
    (framed : Framed state.parent)
    (groupFits : (grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (rowCodec.encode ⟨multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (helperRole sourceRole : NativeBrakedownCalibration.Role)
    (helperBuilt : NativeBrakedownParameters.build NativeGoldBlockCode.description helper = some (roleGeometry helperRole))
    (sourceBuilt : ∀ index < state.sources.val.length,
      NativeBrakedownParameters.build NativeGoldBlockCode.description (parameters index) = some (roleGeometry sourceRole))
    (algebra : OpeningKeyBudget state.parent.profile (program params data state.parent) world 0)
    (openingFits : ∀ requests finished,
      wireRequests data.requests = some requests →
      (run (program params data state.parent) world).run.1 = some finished →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems (data.requests.val.map Request.repetitions)
        data.roots.val finished.inputs.helperClaims helpers = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root finished.inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      NativeBabyBearBatchTranscript.LookupClaimFramesFit finished.inputs.source.query data.sourceValues ∧
      (∀ parent after,
        (run (NativeBabyBearBatchTranscript.collectSourceClaims { state with parent := parent } parameters
          requests finished.inputs.source.query data.sourceValues) world).run.1 = some after →
        NativeBabyBearBatchTranscript.SourceFramesFit after.state openings)) :
    OpeningKeyBudget state.parent.profile (verify params data state helper helperFuel helpers parameters sourceFuel openings)
      world (((data.requests.val.map Request.repetitions).sum : ENNReal) * roleRate helperRole +
        (((min openings.length state.sources.val.length : ℕ) : ENNReal) * roleRate sourceRole)) := by
  unfold verify
  split
  · exact OpeningKeyBudget.pure state.parent.profile none world _
  next requests encoded =>
    let budget := ((data.requests.val.map Request.repetitions).sum : ENNReal) * roleRate helperRole +
      (((min openings.length state.sources.val.length : ℕ) : ENNReal) * roleRate sourceRole)
    change OpeningKeyBudget state.parent.profile _ world budget
    rw [← zero_add budget]
    apply OpeningKeyBudget.bind state.parent.profile world _ _ 0 budget algebra
    cases executed : (run (program params data state.parent) world).run.1 with
    | none => exact OpeningKeyBudget.pure state.parent.profile none world _
    | some finished =>
      obtain ⟨helpersFit, sourcesFit, batchFits⟩ := openingFits requests finished encoded executed
      have extended := program_extends params data state.parent world finished groupFits flatFits executed
      have frames := NativeTranscriptFraming.of_extension framed extended
      have covered := NativeBabyBearBatchTranscript.sharedLookupOpenings_openingKeyBudget helper helperFuel
        finished.inputs.helperQuery helperRole sourceRole helperBuilt
        (data.requests.val.map Request.repetitions) data.roots.val
        finished.inputs.helperClaims helpers helpersFit { state with parent := finished.parent } parameters
        sourceFuel sourceBuilt requests finished.inputs.source.query data.sourceValues openings sourcesFit frames world batchFits
      obtain ⟨_, _, _, profileEq⟩ := extended
      change OpeningKeyBudget finished.parent.profile _ world _ at covered
      rwa [profileEq] at covered

theorem verify_batchIndexKeyBudget (params : Parameters) (data : Data) (state : NativeDeferredOpeningBatch.State)
    (helper : NativeBabyBearColumnChecks.BatchParameters) (helperFuel : ℕ)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List NativeBabyBearColumnAuthentication.Column))
    (parameters : ℕ → NativeBabyBearColumnChecks.BatchParameters) (sourceFuel : ℕ)
    (openings : List NativeBabyBearBatchTranscript.SourceOpening) (world : World)
    (framed : Framed state.parent)
    (groupFits : (grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (rowCodec.encode ⟨multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (algebra : IndexKeyBound (program params data state.parent) world 0)
    (openingFits : ∀ requests finished,
      wireRequests data.requests = some requests →
      (run (program params data state.parent) world).run.1 = some finished →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems (data.requests.val.map Request.repetitions)
        data.roots.val finished.inputs.helperClaims helpers = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root finished.inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      NativeBabyBearBatchTranscript.LookupClaimFramesFit finished.inputs.source.query data.sourceValues ∧
      (∀ parent after,
        (run (NativeBabyBearBatchTranscript.collectSourceClaims { state with parent := parent } parameters
          requests finished.inputs.source.query data.sourceValues) world).run.1 = some after →
        NativeBabyBearBatchTranscript.SourceFramesFit after.state openings)) :
    NativeBabyBearBatchIndexKey.KeyBudget (verify params data state helper helperFuel helpers parameters sourceFuel openings)
      world openings.length := by
  obtain ⟨keys, size, covered⟩ := verify_batchIndexKeyBudget_min params data state helper helperFuel helpers
    parameters sourceFuel openings world framed groupFits flatFits algebra openingFits
  exact ⟨keys, size.trans (Nat.min_le_left _ _), covered⟩

theorem acceptedVerify_fieldBeforeIndex (params : Parameters) (data : Data) (state : NativeDeferredOpeningBatch.State)
    (helper : NativeBabyBearColumnChecks.BatchParameters) (helperFuel : ℕ)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List NativeBabyBearColumnAuthentication.Column))
    (parameters : ℕ → NativeBabyBearColumnChecks.BatchParameters) (sourceFuel : ℕ)
    (openings : List NativeBabyBearBatchTranscript.SourceOpening) (world : World)
    (framed : Framed state.parent)
    (groupFits : (grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (rowCodec.encode ⟨multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (algebra : IndexKeyBound (program params data state.parent) world 0)
    (openingFits : ∀ requests finished,
      wireRequests data.requests = some requests →
      (run (program params data state.parent) world).run.1 = some finished →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems (data.requests.val.map Request.repetitions)
        data.roots.val finished.inputs.helperClaims helpers = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root finished.inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      NativeBabyBearBatchTranscript.LookupClaimFramesFit finished.inputs.source.query data.sourceValues ∧
      (∀ parent after,
        (run (NativeBabyBearBatchTranscript.collectSourceClaims { state with parent := parent } parameters
          requests finished.inputs.source.query data.sourceValues) world).run.1 = some after →
        NativeBabyBearBatchTranscript.SourceFramesFit after.state openings))
    (terminal : Transcript)
    (accepted : (run (verify params data state helper helperFuel helpers parameters sourceFuel openings)
      world).run.1 = some terminal) :
    NativeBabyBearBatchIndexKey.FieldBeforeIndex
      (run (verify params data state helper helperFuel helpers parameters sourceFuel openings) world).run.2 := by
  unfold verify at accepted ⊢
  split at accepted
  · contradiction
  next requests encoded =>
    have head : NativeBabyBearBatchIndexKey.KeyBudget (program params data state.parent) world 0 := by
      obtain ⟨keys, size, covered⟩ := algebra
      refine ⟨keys, size, ?_⟩
      intro key quote offset bytes parsed _ observed
      obtain ⟨index, decoded, _⟩ := Option.bind_eq_some_iff.mp parsed
      exact covered key offset bytes (by simp [decoded]) observed
    apply NativeBabyBearBatchIndexKey.fieldBeforeIndex_bind _ _ world
      (NativeBabyBearBatchIndexKey.fieldBeforeIndex_of_zero_budget _ world head)
    rw [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
    cases executed : (run (program params data state.parent) world).run.1 with
    | none => rw [executed] at accepted; contradiction
    | some finished =>
      rw [executed, Option.elim_some] at accepted
      obtain ⟨helpersFit, sourcesFit, batchFits⟩ := openingFits requests finished encoded executed
      have frames := NativeTranscriptFraming.of_extension framed
        (program_extends params data state.parent world finished groupFits flatFits executed)
      exact NativeBabyBearBatchTranscript.acceptedSharedLookupOpenings_fieldBeforeIndex helper helperFuel
        finished.inputs.helperQuery (data.requests.val.map Request.repetitions) data.roots.val
        finished.inputs.helperClaims helpers helpersFit { state with parent := finished.parent } parameters
        sourceFuel requests finished.inputs.source.query data.sourceValues openings sourcesFit frames world terminal
        batchFits accepted

theorem wireRequest_spec (request : Request) (wire : NativeLookupRequestWire.Request)
    (accepted : wireRequest request = some wire) :
    wire.sourceSlots.val = request.sourceSlots ∧ wire.config.logicalLength = request.logicalLength ∧
      wire.config.repetitions.val = request.repetitions ∧
      wire.config.table.val = request.table.map NativeBabyBearBatchRoot.wireRow := by
  unfold wireRequest at accepted
  split at accepted
  · cases Option.some.inj accepted
    exact ⟨rfl, rfl, rfl, rfl⟩
  · contradiction

/-- The ordered wire requests and grouped multiplicity bytes recover
the full BabyBear requests used by the lookup sampler. -/
theorem requests_eq_of_wire_and_grouped
    (left right : NativePrefixCodec.Vector Request) (wire : NativePrefixCodec.Vector NativeLookupRequestWire.Request)
    (leftWire : wireRequests left = some wire) (rightWire : wireRequests right = some wire)
    (sameGrouped : grouped left = grouped right) : left = right := by
  have parsed (requests : NativePrefixCodec.Vector Request)
      (built : wireRequests requests = some wire) : requests.val.mapM wireRequest = some wire.val := by
    unfold wireRequests at built
    obtain ⟨items, encoded, returned⟩ := Option.bind_eq_some_iff.mp built
    split at returned
    · cases Option.some.inj returned
      exact encoded
    · contradiction
  have groupedEq := congrArg Subtype.val
    ((NativePrefixCodec.vector rowCodec).encode_injective sameGrouped)
  change left.val.map Request.multiplicities = right.val.map Request.multiplicities at groupedEq
  have rowInjective : Function.Injective NativeBabyBearBatchRoot.wireRow := by
    intro a b equal
    apply rowCodec.encode_injective
    rw [← NativeBabyBearBatchRoot.wireRow_encode a, ← NativeBabyBearBatchRoot.wireRow_encode b, equal]
  have requestEq (a b : Request) (item : NativeLookupRequestWire.Request)
      (encodedA : wireRequest a = some item) (encodedB : wireRequest b = some item)
      (mult : a.multiplicities = b.multiplicities) : a = b := by
    obtain ⟨slotsA, sizeA, repsA, tableA⟩ := wireRequest_spec a item encodedA
    obtain ⟨slotsB, sizeB, repsB, tableB⟩ := wireRequest_spec b item encodedB
    have slots := slotsA.symm.trans slotsB
    have size := sizeA.symm.trans sizeB
    have reps := repsA.symm.trans repsB
    have table := (List.map_injective_iff.mpr rowInjective) (tableA.symm.trans tableB)
    cases a
    cases b
    cases slots
    cases size
    cases reps
    cases table
    cases mult
    rfl
  have recover (a b : List Request) (items : List NativeLookupRequestWire.Request)
      (encodedA : a.mapM wireRequest = some items) (encodedB : b.mapM wireRequest = some items)
      (mult : a.map Request.multiplicities = b.map Request.multiplicities) : a = b := by
    induction a generalizing b items with
    | nil =>
      cases b
      · rfl
      · contradiction
    | cons first tail ih =>
      cases b with
      | nil => contradiction
      | cons other rest =>
        obtain ⟨headMult, tailMult⟩ := List.cons.inj mult
        simp only [List.mapM_cons] at encodedA encodedB
        obtain ⟨leftItem, leftHead, leftRest⟩ := Option.bind_eq_some_iff.mp encodedA
        obtain ⟨leftTail, leftTailEq, leftDone⟩ := Option.bind_eq_some_iff.mp leftRest
        obtain ⟨rightItem, rightHead, rightRest⟩ := Option.bind_eq_some_iff.mp encodedB
        obtain ⟨rightTail, rightTailEq, rightDone⟩ := Option.bind_eq_some_iff.mp rightRest
        have joined : leftItem :: leftTail = rightItem :: rightTail :=
          Option.some.inj (leftDone.trans rightDone.symm)
        obtain ⟨head, tailEq⟩ := List.cons.inj joined
        subst rightItem rightTail
        exact congrArg₂ List.cons (requestEq first other leftItem leftHead rightHead headMult)
          (ih rest leftTail leftTailEq rightTailEq tailMult)
  exact Subtype.ext (recover left.val right.val wire.val (parsed left leftWire) (parsed right rightWire) groupedEq)

theorem wireRequests_member (requests : NativePrefixCodec.Vector Request)
    (wires : NativePrefixCodec.Vector NativeLookupRequestWire.Request)
    (built : wireRequests requests = some wires) (request : Request) (member : request ∈ requests.val) :
    ∃ wire ∈ wires.val, wireRequest request = some wire := by
  have locate (original : List Request) (encoded : List NativeLookupRequestWire.Request)
      (converted : original.mapM wireRequest = some encoded) (member : request ∈ original) :
      ∃ wire ∈ encoded, wireRequest request = some wire := by
    induction original generalizing encoded with
    | nil => cases member
    | cons head rest ih =>
      simp only [List.mapM_cons] at converted
      obtain ⟨first, firstWire, converted⟩ := Option.bind_eq_some_iff.mp converted
      obtain ⟨later, tailWires, converted⟩ := Option.bind_eq_some_iff.mp converted
      cases Option.some.inj converted
      rcases List.mem_cons.mp member with rfl | inTail
      · exact ⟨first, List.mem_cons_self, firstWire⟩
      · obtain ⟨wire, present, exactWire⟩ := ih later tailWires inTail
        exact ⟨wire, List.mem_cons_of_mem _ present, exactWire⟩
  obtain ⟨encoded, converted, built⟩ := Option.bind_eq_some_iff.mp built
  split at built
  · cases Option.some.inj built
    exact locate requests.val encoded converted member
  · contradiction

/-- The terminal job and the deferred source stage use the same native
request, including the original order of its source slots. -/
theorem prepared_job_wire_request (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (roots : NativePrefixCodec.Vector Digest) (lookupFuel equalityFuel : ℕ) (child : Transcript) (world : World)
    (ready : NativeBabyBearLookupPrelude.Ready)
    (prepared : (run (NativeBabyBearLookupPrelude.prepare n requests roots lookupFuel equalityFuel child) world).run.1 =
      some ready)
    (wires : NativePrefixCodec.Vector NativeLookupRequestWire.Request)
    (encoded : wireRequests requests = some wires)
    (job : NativeBabyBearLookupTerminal.Job) (member : job ∈ ready.jobs) :
    ∃ wire ∈ wires.val, job.logicalLength = wire.config.logicalLength ∧ job.sourceSlots = wire.sourceSlots.val := by
  obtain ⟨request, present, logical, slots⟩ := NativeBabyBearLookupPrelude.prepare_job_request
    n requests roots lookupFuel equalityFuel child world ready prepared job member
  obtain ⟨wire, inWires, exactWire⟩ := wireRequests_member requests wires encoded request present
  obtain ⟨wireSlots, wireLength, _, _⟩ := wireRequest_spec request wire exactWire
  exact ⟨wire, inWires, logical.trans wireLength.symm, slots.trans wireSlots.symm⟩

/-- Successful opening verification uses the precise queries and parent
returned by the preceding algebra-child execution. -/
theorem verify_origin (params : Parameters) (data : Data) (state : NativeDeferredOpeningBatch.State)
    (helper : NativeBabyBearColumnChecks.BatchParameters) (helperFuel : ℕ)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List NativeBabyBearColumnAuthentication.Column))
    (parameters : ℕ → NativeBabyBearColumnChecks.BatchParameters) (sourceFuel : ℕ)
    (openings : List NativeBabyBearBatchTranscript.SourceOpening) (world : World) (next : Transcript)
    (accepted : (run (verify params data state helper helperFuel helpers parameters sourceFuel openings) world).run.1 =
      some next) :
    ∃ requests finished,
      wireRequests data.requests = some requests ∧
      (run (program params data state.parent) world).run.1 = some finished ∧
      (run (NativeBabyBearBatchTranscript.verifySharedLookupOpenings helper helperFuel finished.inputs.helperQuery
        (data.requests.val.map Request.repetitions) data.roots.val finished.inputs.helperClaims helpers
        { state with parent := finished.parent } parameters sourceFuel requests finished.inputs.source.query
        data.sourceValues openings) world).run.1 = some next := by
  unfold verify at accepted
  split at accepted
  · contradiction
  next requests encoded =>
    simp only [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
    cases result : (run (program params data state.parent) world).run.1 with
    | none =>
      rw [result] at accepted
      contradiction
    | some finished =>
      rw [result] at accepted
      exact ⟨requests, finished, encoded, rfl, accepted⟩

end

end FormalProof4FHE.HasteBoots.NativeBabyBearLookupChild
