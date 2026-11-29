module
public import FormalProof4FHE.HasteBoots.EqualityCandidateKernel
import all Init.Data.String.Defs
@[expose] public section

/-! Original equality inputs end in native field-request frames. They cannot
be parent-seed request keys, including after collector suspension and before
receipt finalization. No later scalar parser is used for this separation. -/
namespace FormalProof4FHE.HasteBoots.EqualityInputSeparation
open InputIndexedOracle (Input World)
open NativeTranscript (Transcript)
open NativeExtensionFields (Goldilocks3 goldilocksBasis)
open NativeFields (goldilocksModulus)
open NativeLookupEquality (Machine Draw)
open ReceiptSequence (Framed)
open OracleProgram (run)
noncomputable section

def fieldFrame (label : Input) (p count : ℕ) : TranscriptFrame.Frame :=
  ⟨4, label, TranscriptFrame.littleEndian 16 p ++ TranscriptFrame.littleEndian 8 count⟩

theorem field_frames (state : Transcript) (label : Input) (p count : ℕ) (old : Framed state)
    (labelFits : label.length < TranscriptFrame.lengthLimit) :
    ∃ before, TranscriptFrame.decodeAll (NativeTranscript.beginField state label p count).run.1.pending.input =
      some (before ++ [fieldFrame label p count]) := by
  obtain ⟨frames,decoded⟩ := old
  obtain ⟨valid,bytes⟩ := TranscriptFrame.decodeAll_sound _ _ decoded
  let field := fieldFrame label p count
  have fieldValid : TranscriptFrame.Valid field := ⟨labelFits,by
    simp only [field,fieldFrame,List.length_append,TranscriptFrame.littleEndian_length]; decide +kernel⟩
  have allValid : ∀ frame ∈ frames++[field], TranscriptFrame.Valid frame := by
    intro frame member
    rcases List.mem_append.mp member with old | added
    · exact valid frame old
    · obtain rfl := List.mem_singleton.mp added
      exact fieldValid
  have input : (NativeTranscript.beginField state label p count).run.1.pending.input = TranscriptFrame.encodeMany (frames++[field]) := by
    change state.input ++ TranscriptFrame.encode field = _
    rw [bytes,SingleOpeningExposure.encodeMany_append]
    simp only [TranscriptFrame.encodeMany,List.append_nil]
  rw [input]
  exact ⟨frames, TranscriptFrame.decodeAll_encodeMany _ allValid⟩

theorem field_rejected (state : Transcript) (label : Input) (p count : ℕ) (old : Framed state)
    (labelFits : label.length < TranscriptFrame.lengthLimit) :
    NativeParentInputView.parseParent (NativeTranscript.beginField state label p count).run.1.pending.input = none := by
  obtain ⟨frames, decoded⟩ := field_frames state label p count old labelFits
  have rejected : ¬ NativeParentInputView.isSeedFrames (frames ++ [fieldFrame label p count]) := by
    simp only [NativeParentInputView.isSeedFrames, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append]
    cases frames.reverse <;> simp [fieldFrame]
  simp only [NativeParentInputView.parseParent, decoded, Option.bind_some, ite_eq_right rejected]

theorem begin_rejected (p degree w n : ℕ) (state : Transcript) (old : Framed state)
    (descriptorFits : (NativeExtensionDescriptor.descriptor degree w).length < TranscriptFrame.lengthLimit) :
    NativeParentInputView.parseParent (TypedFieldVector.beginExecute p degree w n state NativeLookupEquality.pointLabel).1.phase.pending.input = none := by
  have prepared := ReceiptSequence.prepare state .vector degree w old descriptorFits
  exact field_rejected _ _ p (n * degree) prepared.1 (by decide +kernel)

def PendingKeys {n : ℕ} {K : Type} (property : Input → Prop) (machine : Machine n K) : Prop :=
  (∀ field, machine.active = some field → property field.phase.pending.input) ∧
    ∀ draw ∈ machine.draws, property draw.coefficients.phase.pending.input

abbrev Separated {n : ℕ} {K : Type} (machine : Machine n K) : Prop :=
  PendingKeys (fun input => NativeParentInputView.parseParent input = none) machine

theorem initial {K : Type} (property : Input → Prop) (n : ℕ) (transcript : Transcript) (roots : List NativeRootMessage.Digest) (fits : roots.length < 2^64) :
    PendingKeys property (NativeLookupEquality.initial (K := K) n transcript roots fits) := by
  constructor <;> simp [NativeLookupEquality.initial]

variable {p degree : ℕ} {K : Type} [Field K] [Algebra (ZMod p) K]

theorem tick {n : ℕ} (property : Input → Prop) (basis : Module.Basis (Fin degree) (ZMod p) K) (w : ℕ)
    (begin : ∀ state, Framed state →
      property (TypedFieldVector.beginExecute p degree w n state NativeLookupEquality.pointLabel).1.phase.pending.input)
    (machine : Machine n K) (world : World) (earlier : List TranscriptFrame.Frame)
    (ordered : EqualityReceiptOrder.Ordered world earlier machine) (separated : PendingKeys property machine) :
    PendingKeys property (NativeLookupEquality.tickExecute basis w machine world).1 := by
  by_cases done : machine.remaining = 0
  · simpa only [NativeLookupEquality.tickExecute,done,ite_true] using separated
  · cases active : machine.active with
    | none =>
      simp only [NativeLookupEquality.tickExecute,done,ite_false,active,PendingKeys]
      refine ⟨?_,separated.2⟩
      intro field same
      cases Option.some.inj same
      exact begin machine.transcript ordered.1
    | some field =>
      have rejected := separated.1 field active
      have header := NativeTranscriptExtension.execute_fields p 1 field world
      cases result : (NativeFieldVector.driveExecute p 1 field world).1 with
      | suspended next =>
        have state := congrArg NativeFieldVector.stateOf result
        rw [NativeFieldVector.driveExecute,NativeFieldVector.finish_state] at state
        change (NativeFieldVector.execute p 1 field world).1 = next at state
        rw [state] at header
        have nextRejected : property next.phase.pending.input := by rw [header.1]; exact rejected
        simp only [NativeLookupEquality.tickExecute,done,ite_false,active,result,PendingKeys]
        exact ⟨by intro field same; cases Option.some.inj same; exact nextRejected,separated.2⟩
      | finished next transcript =>
        have state := congrArg NativeFieldVector.stateOf result
        rw [NativeFieldVector.driveExecute,NativeFieldVector.finish_state] at state
        change (NativeFieldVector.execute p 1 field world).1 = next at state
        rw [state] at header
        simp only [NativeLookupEquality.tickExecute,done,ite_false,active,result,PendingKeys]
        refine ⟨by simp,?_⟩
        intro draw member
        rcases List.mem_append.mp member with old | added
        · exact separated.2 draw old
        · cases List.mem_singleton.mp added
          rw [header.1]
          exact rejected

theorem execute {n : ℕ} (property : Input → Prop) (basis : Module.Basis (Fin degree) (ZMod p) K) (w fuel : ℕ)
    (descriptorFits : (NativeExtensionDescriptor.descriptor degree w).length < TranscriptFrame.lengthLimit)
    (begin : ∀ state, Framed state →
      property (TypedFieldVector.beginExecute p degree w n state NativeLookupEquality.pointLabel).1.phase.pending.input)
    (machine : Machine n K) (world : World) (earlier : List TranscriptFrame.Frame)
    (ordered : EqualityReceiptOrder.Ordered world earlier machine) (separated : PendingKeys property machine) :
    PendingKeys property (NativeLookupEquality.execute basis w fuel machine world).1 := by
  induction fuel generalizing machine with
  | zero => exact separated
  | succ fuel ih =>
    exact ih _ (EqualityReceiptOrder.tick basis w machine world earlier descriptorFits ordered)
      (tick property basis w begin machine world earlier ordered separated)

theorem request_preserves (property : Input → Prop) (basis : Module.Basis (Fin degree) (ZMod p) K) (w n fuel : ℕ)
    (descriptorFits : (NativeExtensionDescriptor.descriptor degree w).length < TranscriptFrame.lengthLimit)
    (begin : ∀ state, Framed state →
      property (TypedFieldVector.beginExecute p degree w n state NativeLookupEquality.pointLabel).1.phase.pending.input)
    (transcript : Transcript) (roots : List NativeRootMessage.Digest) (fits : roots.length < 2^64)
    (world : World) (old : Framed (NativeLookupEquality.bindRoots transcript roots fits)) :
    PendingKeys property (run (NativeLookupEquality.request basis w n fuel transcript roots fits) world).run.1 := by
  rw [NativeLookupEquality.request,NativeLookupEquality.run_steps]
  exact execute property basis w fuel descriptorFits begin _ world _ (EqualityReceiptOrder.initial n transcript roots fits world old) (initial property n transcript roots fits)

theorem request (basis : Module.Basis (Fin degree) (ZMod p) K) (w n fuel : ℕ)
    (descriptorFits : (NativeExtensionDescriptor.descriptor degree w).length < TranscriptFrame.lengthLimit)
    (transcript : Transcript) (roots : List NativeRootMessage.Digest) (fits : roots.length < 2^64)
    (world : World) (old : Framed (NativeLookupEquality.bindRoots transcript roots fits)) :
    Separated (run (NativeLookupEquality.request basis w n fuel transcript roots fits) world).run.1 :=
  request_preserves _ basis w n fuel descriptorFits
    (fun state framed => begin_rejected p degree w n state framed descriptorFits) transcript roots fits world old

open NativeGoldHelperVerification (Context)
open NativePrefixCodec (Vector)
open NativeGoldBatchOpening (Opening)

/-- Successful original preparation derives separation for every retained
native equality draw, without a supplied request-suffix certificate. -/
theorem original {ctx : Context (Vector Opening)} {world : World} {body : NativeSharedLookupBody.Bound}
    (origin : AllocatedLookupIdentity.NativeOrigin ctx world body)
    (rootsFit : (NativeRootMessage.encode ctx.proof.roots.val ctx.proof.roots.property).length < TranscriptFrame.lengthLimit)
    (draw : Draw origin.geometry.geometry.1.val Goldilocks3) (member : draw ∈ origin.ready.machine.draws) :
    NativeParentInputView.parseParent draw.coefficients.phase.pending.input = none := by
  have header := NativeForkAncestry.start_header world
    (run (NativeSharedLookupParent.prepare NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests) world).run.1.1
    ctx.proof.multiplicities
  obtain ⟨suffix,valid,bytes⟩ := header
  have decoded := TranscriptFrame.decodeAll_encodeMany _ valid
  rw [← bytes] at decoded
  have old : ReceiptSequence.Framed
      (LookupExecutionOrigin.childStart NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests ctx.proof world) := ⟨_,decoded⟩
  have batch := LookupBatchReceiptOrder.execute goldilocksBasis 7 ctx.lookupFuel _ world _ (by decide +kernel)
    (LookupBatchReceiptOrder.initial (NativeLookupBatch.schedule ctx.requests.property.le
      (fun i => (NativeSharedLookupParent.models ctx.requests i).sampling)) _ world old)
  have contract := NativeSharedLookupPrelude.protocol_contract ctx.requests.property.le (NativeSharedLookupParent.models ctx.requests)
    origin.geometry.geometry.1 ctx.proof.values.multiplicities ctx.proof.values.roots ctx.proof.roots.property
    7 ctx.lookupFuel ctx.equalityFuel _ world origin.ready origin.prepared
  obtain ⟨child,finished,machine,_⟩ := contract.lookup
  have childFramed := batch.1
  simp only [LookupReceiptBatchLineage.current,finished] at childFramed
  have bound := ReceiptSequence.absorb child 1 NativeLookupEquality.rootsLabel
    (NativeRootMessage.encode ctx.proof.values.roots ctx.proof.roots.property) childFramed
    ⟨by change NativeLookupEquality.rootsLabel.length < _; decide +kernel,rootsFit⟩ (by decide)
  have separated := request goldilocksBasis 7 origin.geometry.geometry.1.val ctx.equalityFuel (by decide +kernel) child ctx.proof.values.roots ctx.proof.roots.property world bound.1
  rw [← machine] at separated
  exact separated.2 draw member

end
end FormalProof4FHE.HasteBoots.EqualityInputSeparation
