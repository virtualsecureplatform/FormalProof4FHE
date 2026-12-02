module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductEqualityExposure
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsAlgebraicWork
public import FormalProof4FHE.HasteBoots.NativeGoldRelationCandidates
@[expose] public section

/-! The relation instance of the key-product ZeroCheck of the final key
switch. Its candidates at a first read are the factor tables of the relation
frame decoded from the stream input: every factor is read by the common
decoder of the final-coefficient parameter object at its key, with the owner
log selected by the earlier observations.

Claimed: for an accepted key-switch entry run with thirteen digits, the keys
bound by the relation frame are, in order, the context/root keys of the 27
factor views (`keys`); on every first-read input from which the decoder
returns the bound frame, the candidate tables `source factors` of
`ConstructedGoldPbsProductExposure` are the member of the instance at the
first-read prefix (`member`); the decoder returns the bound frame on the
input of the equality stream (`equality_decoded`). Not claimed: any
probability bound. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductCandidates
open ConstructedGoldPbsIncrementSplit (Factor Factors)
open ConstructedGoldPbsProductExposure (source)
open ConstructedGoldPbsAlgebraicWork (parameters)
open ConstructedGoldPbsOpeningWork (targetOrigin)
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program nativeContext)
open ConstructedGoldClassicalExtractionSourceOutput (radius)
open ClassicalGoldRoleBundle (Bundle)
open NativeGoldRelationCandidates (Member Candidates Reader keyed tables reading)
open NativeGoldRelationPreflight (contexts roots)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeGoldPackedZeroFieldInvariant (fieldPhase)
open NativeTranscriptFraming (Framed)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (Input World)
open OracleProgram (Program run runPrefix)
noncomputable section

/-- Every factor of the key-product relation is read as a final-coefficient source. -/
def reader (bundle : Bundle) (dummy : Digest) : Reader :=
  fun _ key log width => reading (parameters bundle)
    (GoldCommonSourceTable.rectangular (parameters bundle) (targetOrigin bundle).primitive (targetOrigin bundle).capacity
      dummy key.1 key.2 log radius) width

/-- The relation instance of the key-product ZeroCheck. -/
def candidates (bundle : Bundle) (dummy : Digest) : Candidates := keyed (reader bundle dummy)

theorem candidates_size (bundle : Bundle) (dummy : Digest) (history : List Observation) (input : Input) :
    (candidates bundle dummy history input).length ≤ input.length :=
  NativeGoldRelationCandidates.keyed_size _ history input

theorem forall₂_index {α β : Type} {relation : α → β → Prop} {left : List α} {right : List β}
    (related : List.Forall₂ relation left right) (index : ℕ) (value : α) (found : left[index]? = some value) :
    ∃ other, right[index]? = some other ∧ relation value other := by
  induction related generalizing index with
  | nil => cases found
  | cons head _ ih =>
    cases index with
    | zero =>
      cases Option.some.inj found
      exact ⟨_,rfl,head⟩
    | succ index => exact ih index found

variable {Memory : Type} {dummy : Digest} {ctx : Context Memory} {world : World} {prior : Prefix Memory}
  {reached : Reached Memory} {history : List Observation}

/-- The bound keys are, in order, the context/root keys of the factor views. -/
theorem keys (memory : Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    {slot : ℕ} (factor : Factor dummy ctx world prior reached history slot) :
    reached.product.prepared.keys.val[slot]? = some (factor.view.context,factor.receipt.call.source.root) := by
  let single := ctx.monomial.accumulator.radix.ntt.single
  let batch := ctx.monomial.accumulator.radix.ntt.batch
  have outer := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) single batch prior.progress.memory world reached _ outer.2
  have front := NativeGoldKeySwitchPrefix.program_origin (nativeContext ctx prior).front single batch prior.progress.memory world
    reached.product.front reached.product.ntt reached.product.context _ native.front
  have preflight := NativeGoldRelationAccepted.source_origin reached.product.context single reached.product.ntt.memory world
    reached.product.prepared reached.product.machine reached.product.claim reached.product.query reached.product.parent
    reached.product.progress front.verified
  obtain ⟨key,found,hashed,root⟩ := forall₂_index preflight.2.2.2 slot _ factor.source
  have sameContext : key.1 = factor.view.context := Option.some.inj (hashed.symm.trans factor.view.hashed)
  rw [found]
  exact congrArg some (Prod.ext sameContext root)

/-- On a first-read input from which the decoder returns the bound relation
frame, the candidate tables of the factor views in the full history are the
member of the instance at the first-read prefix. -/
theorem member {A : Type} (memory : Memory) (outer : Program A) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (digits : reached.product.front.bound.digits.val = 13)
    (factors : Factors dummy ctx world prior reached (run outer world).run.2) {input : Input}
    (first : ProgramFirstStreamRead.First outer world input)
    (decoded : NativeGoldRelationKeyDecoder.decode input =
      some (reached.product.context.shape,contexts reached.product.prepared.keys,roots reached.product.prepared.keys)) :
    (⟨reached.product.context.shape,source factors⟩ : Member) ∈
      candidates ctx.monomial.accumulator.radix.ntt.bundle dummy (runPrefix first.position outer world).run.2 input := by
  let single := ctx.monomial.accumulator.radix.ntt.single
  let batch := ctx.monomial.accumulator.radix.ntt.batch
  have outerAt := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) single batch prior.progress.memory world reached _ outerAt.2
  have front := NativeGoldKeySwitchPrefix.program_origin (nativeContext ctx prior).front single batch prior.progress.memory world
    reached.product.front reached.product.ntt reached.product.context _ native.front
  have assembled := NativeGoldKeySwitchPrefix.productContext_spec _ _ _ _ front.assembled
  have count27 : reached.product.context.shape.numFactors.val = 27 := by
    rw [NativeGoldKeySwitchWire.productShape_count _ _ _ assembled.1,digits]
  have listed := NativeGoldRelationCandidates.keyed_member (reader ctx.monomial.accumulator.radix.ntt.bundle dummy)
    (runPrefix first.position outer world).run.2 input _ decoded
  rw [NativeGoldRelationKeyDecoder.sources_keys] at listed
  have same : source factors = tables (reader ctx.monomial.accumulator.radix.ntt.bundle dummy)
      (runPrefix first.position outer world).run.2 reached.product.context.shape reached.product.prepared.keys.val := by
    funext factor
    have inside : factor.val < 27 := by
      rw [← count27]
      exact factor.isLt
    have key := keys memory work progress computed (factors ⟨factor.val,inside⟩)
    have mentioned : ((factors ⟨factor.val,inside⟩).view.context,(factors ⟨factor.val,inside⟩).receipt.call.source.root) ∈
        NativeRootInputView.relationSources
          (reached.product.context.shape,contexts reached.product.prepared.keys,roots reached.product.prepared.keys) := by
      rw [NativeGoldRelationKeyDecoder.sources_keys]
      exact List.mem_of_getElem? key
    have cut := NativeGoldRelationCandidates.frozen dummy first _ decoded _ mentioned
    have owner := NativeGoldSingleSourceMeaning.View.selected_log (factors ⟨factor.val,inside⟩).view
    have log : SourceHistoryOwnerLog.selected (runPrefix first.position outer world).run.2
        (factors ⟨factor.val,inside⟩).view.context (factors ⟨factor.val,inside⟩).receipt.call.source.root =
        (factors ⟨factor.val,inside⟩).view.log := cut.symm.trans owner
    unfold source tables
    rw [dite_eq_left inside]
    simp only [key]
    unfold reader
    simp only [log]
    exact NativeGoldRelationCandidates.reading_view (factors ⟨factor.val,inside⟩).view
      (parameters ctx.monomial.accumulator.radix.ntt.bundle) (factors ⟨factor.val,inside⟩).parameters
      (targetOrigin ctx.monomial.accumulator.radix.ntt.bundle).primitive
      (targetOrigin ctx.monomial.accumulator.radix.ntt.bundle).capacity radius reached.product.context.shape.width.val
  rw [same]
  exact listed

/-- Framing, relation frame and sizes of an accepted product relation. -/
theorem bound (memory : Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    Framed reached.product.context.parent ∧
      reached.product.prepared.parent = NativeGoldRelationPreflight.bindSources reached.product.context.parent
        reached.product.context.shape reached.product.prepared.keys ∧
      NativeGoldSingleZeroFrameBounds.Small reached.product.context.shape ∧
      TranscriptFrame.Valid ⟨1,NativeRootInputView.relationLabel,
        NativeGoldRelationPreflight.payload reached.product.context.shape reached.product.prepared.keys⟩ := by
  let original := ctx.monomial.accumulator.radix.ntt
  have frames := ConstructedGoldClassicalMonomialFrames.initialized_full ctx memory world prior reached _ computed
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) original.single original.batch prior.progress.memory world reached _ actual.2
  have dimensions := ConstructedGoldClassicalKeySwitchEntry.initialized_dimensions ctx memory world prior reached work progress computed
  have entered := ConstructedGoldPbsProductFrames.product_entry (nativeContext ctx prior).front original.single original.batch
    prior.progress.memory world reached.product native.front dimensions.2.2.1.le dimensions.2.2.2.le
    (ConstructedGoldPbsProductFrames.bounds ctx prior)
  have front := NativeGoldKeySwitchPrefix.program_origin (nativeContext ctx prior).front original.single original.batch prior.progress.memory world
    reached.product.front reached.product.ntt reached.product.context _ native.front
  have preflight := NativeGoldRelationAccepted.source_origin reached.product.context original.single reached.product.ntt.memory world
    reached.product.prepared reached.product.machine reached.product.claim reached.product.query reached.product.parent
    reached.product.progress front.verified
  have sourceCount := ((NativeGoldRelationPreflight.sourceCheck_iff _ _).mp preflight.2.1).2.1
  have keyCount : reached.product.prepared.keys.val.length ≤ 2^21 := by
    rw [← preflight.2.2.2.length_eq,sourceCount]
    exact entered.2.2.1
  exact ⟨NativeTranscriptFraming.of_extension frames entered.1,preflight.2.2.1,entered.2.1,
    NativeGoldRelationKeyDecoder.frame_valid _ _ entered.2.1 keyCount⟩

/-- The decoder returns the bound relation frame on the equality stream input. -/
theorem equality_decoded (memory : Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (draw : NativeGoldPackedZeroVerifier.Draw) (points : List (List NativeFieldRepresentation.GoldWord))
    (facts : NativeGoldSingleEqualityData.Facts world reached.product.prepared.parent reached.product.context.shape
      reached.product.machine.inner draw points) :
    NativeGoldRelationKeyDecoder.decode (fieldPhase draw.request).pending.input =
      some (reached.product.context.shape,contexts reached.product.prepared.keys,roots reached.product.prepared.keys) := by
  obtain ⟨framed,bindingAt,small,valid⟩ := bound memory work progress computed
  refine NativeGoldRelationKeyDecoder.decode_complete reached.product.context.parent (fieldPhase draw.request).pending framed _ _ valid ?_
  intro marker named
  rw [← bindingAt]
  exact NativeGoldRelationKeyDecoder.request_avoiding reached.product.prepared.parent reached.product.context.shape draw.request
    facts.header small marker named

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductCandidates
