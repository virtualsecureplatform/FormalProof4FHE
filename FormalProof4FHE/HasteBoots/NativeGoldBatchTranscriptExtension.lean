module

public import FormalProof4FHE.HasteBoots.NativePrimeIndexExtension
public import FormalProof4FHE.HasteBoots.NativeGoldBatchReadExposure
import all Init.Data.String.Defs
@[expose] public section

/-! Actual successful batch PCS execution preserves valid append-only transcript ancestry. Domains bound the original serialized binding and response messages; prime and atomic sampler receipts are handled by their real transitions. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldBatchTranscriptExtension
open NativeGoldBatchPcsProgram (Context Prepared Completion Scheduler)
open NativeGoldBlockCode (description)
open NativeRootMessage (Digest)
open NativeTranscript (Transcript utf8)
open NativeTranscriptExtension (Extends)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def PayloadFits (ctx : Context) : Prop :=
  128 + (NativeGoldBatchBinding.queriesCodec.encode ctx.queries).length +
    (NativeGoldBatchBinding.valuesCodec.encode ctx.values).length < TranscriptFrame.lengthLimit

def ResponsesFit (ctx : Context) : Prop :=
  (NativeLookupRequestWire.rowCodec.encode ctx.opening.test ++
    (NativePrefixCodec.vector NativeLookupRequestWire.rowCodec).encode ctx.opening.evaluations).length < TranscriptFrame.lengthLimit

def Domain (ctx : Context) : Prop := PayloadFits ctx ∧ ResponsesFit ctx

theorem bind_many (parent : Transcript) (context root : Digest)
    (queries : NativePrefixCodec.Vector NativeGoldPcsWire.Query) (values : NativePrefixCodec.Vector NativeLookupRequestWire.Row)
    (fits : 128 + (NativeGoldBatchBinding.queriesCodec.encode queries).length +
      (NativeGoldBatchBinding.valuesCodec.encode values).length < TranscriptFrame.lengthLimit) :
    Extends parent (NativeGoldBatchBinding.appendBound parent context root queries values) := by
  apply NativeTranscriptExtension.absorb parent 1 (utf8 "mw batched row-code v1") _
  simpa only [NativeGoldBatchExposure.frame,← NativeGoldBatchRootMentions.payload_encode] using
    NativeGoldBatchReadExposure.frame_valid context root queries values fits

theorem bind_responses (parent : Transcript) (opening : NativeGoldBatchOpening.Opening)
    (fits : (NativeLookupRequestWire.rowCodec.encode opening.test ++
      (NativePrefixCodec.vector NativeLookupRequestWire.rowCodec).encode opening.evaluations).length < TranscriptFrame.lengthLimit) :
    Extends parent (NativeGoldBatchOpening.bindResponses parent opening) := by
  apply NativeTranscriptExtension.absorb parent 1 (utf8 "mw batch linear responses") _
  constructor
  · change (utf8 "mw batch linear responses").length < TranscriptFrame.lengthLimit
    decide +kernel
  · exact fits

private theorem prepared_using (ctx : Context) (world : World) (work : Prepared)
    (executed : (run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (relation : Transcript → Transcript → Prop)
    (step : ∀ {first middle last}, relation first middle → relation middle last → relation first last)
    (bind : ∀ context, relation ctx.parent
      (NativeGoldBatchBinding.appendBound ctx.parent context ctx.root ctx.queries ctx.values))
    (collect : ∀ bound (count : NativeUsizeMessage.Usize) state next,
      (run (NativePrimeRequest.request NativeFields.goldilocksModulus ctx.fieldFuel bound .vector
        NativeGoldBatchPrelude.randomLabel count) world).run.1 = .finished state next → relation bound next)
    (responses : ∀ next, relation next (NativeGoldBatchOpening.bindResponses next ctx.opening))
    (index : ∀ parent sample,
      (run (NativeIndexRequest.request parent NativeGoldBatchColumns.label
        (description.row.blocks ctx.parameters.code) ctx.parameters.queries) world).run.1 = some sample →
      relation parent sample.transcript) :
    relation ctx.parent work.sample.transcript := by
  obtain ⟨geometry,binding,state,weights,sample,planRoot,test,evaluations,jobs,prior,_,_,_,_,rfl⟩ :=
    NativeGoldBatchPcsProgram.prepared_origin ctx world work executed
  obtain ⟨next,prelude,_,drawn,_⟩ := NativeGoldBatchColumns.columns_origin description ctx.parameters ctx.parent ctx.root ctx.queries ctx.values
    ctx.opening ctx.fieldFuel world geometry binding state weights sample prior
  obtain ⟨_,bound,_,sampled⟩ := NativeGoldBatchPrelude.sampling_origin description ctx.parameters ctx.parent ctx.root ctx.queries ctx.values
    ctx.opening ctx.fieldFuel world geometry binding (.finished state next) prelude
  obtain ⟨_,context,_,same,_⟩ := NativeGoldBatchBinding.bound_origin description.row ctx.parameters ctx.parent ctx.root ctx.queries ctx.values world binding bound
  have first : relation ctx.parent binding.parent := by
    rw [congrArg NativeGoldBatchBinding.Bound.parent same]
    exact bind context
  exact step first
    (step (collect binding.parent geometry.randomCount state next sampled) (step (responses next) (index _ sample drawn)))

/-- All byte receipts and atomic responses preserve the actual framed parent,
including arbitrary canonical-candidate rejection before this successful prefix. -/
theorem prepared (ctx : Context) (world : World) (work : Prepared)
    (executed : (run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (domain : Domain ctx) : Extends ctx.parent work.sample.transcript :=
  prepared_using ctx world work executed Extends Extends.trans
    (fun context => bind_many ctx.parent context ctx.root ctx.queries ctx.values domain.1)
    (fun bound count state next computed => NativePrimeIndexExtension.prime_finished NativeFields.goldilocksModulus
      ctx.fieldFuel bound .vector NativeGoldBatchPrelude.randomLabel count world (by decide +kernel) state next computed)
    (fun next => bind_responses next ctx.opening domain.2)
    (fun parent sample computed => NativePrimeIndexExtension.index_accepted parent NativeGoldBatchColumns.label
      (description.row.blocks ctx.parameters.code) ctx.parameters.queries world sample (by decide +kernel) computed)

open NativeTranscriptFraming (AvoidingExtension)

def Marker (marker : TranscriptFrame.Frame) : Prop :=
  marker.kind = 1 ∧ ∀ label ∈ [utf8 "mw batched row-code v1", utf8 "mw batch linear responses",
    utf8 "typed request kind", utf8 "field challenge kind", utf8 "index domain"], marker.label ≠ label

theorem prepared_avoiding (ctx : Context) (world : World) (work : Prepared)
    (executed : (run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (domain : Domain ctx) (marker : TranscriptFrame.Frame) (safe : Marker marker) :
    AvoidingExtension marker ctx.parent work.sample.transcript := by
  apply prepared_using ctx world work executed (AvoidingExtension marker) AvoidingExtension.trans
  · intro context
    refine AvoidingExtension.absorb marker ctx.parent ⟨1, utf8 "mw batched row-code v1",
      NativeGoldBatchBinding.payload context ctx.root ctx.queries ctx.values⟩ ?_ ?_
    · simpa only [NativeGoldBatchExposure.frame, ← NativeGoldBatchRootMentions.payload_encode] using
        NativeGoldBatchReadExposure.frame_valid context ctx.root ctx.queries ctx.values domain.1
    · intro same
      exact safe.2 _ (by simp) (congrArg (·.label) same)
  · intro bound count state next computed
    exact NativePrimeIndexExtension.prime_finished_avoiding marker NativeFields.goldilocksModulus ctx.fieldFuel
      bound .vector NativeGoldBatchPrelude.randomLabel count world (by decide +kernel)
      (safe.2 _ (by simp)) (safe.2 _ (by simp)) (by rw [safe.1]; decide) (by rw [safe.1]; decide) state next computed
  · intro next
    exact AvoidingExtension.absorb marker next ⟨1, utf8 "mw batch linear responses", _⟩
      ⟨by change (utf8 "mw batch linear responses").length < _; decide +kernel, domain.2⟩
      (fun same => safe.2 _ (by simp) (congrArg (·.label) same))
  · intro parent sample computed
    exact NativePrimeIndexExtension.index_accepted_avoiding marker parent NativeGoldBatchColumns.label
      (description.row.blocks ctx.parameters.code) ctx.parameters.queries world sample (by decide +kernel)
      (safe.2 _ (by simp)) (by rw [safe.1]; decide) (by rw [safe.1]; decide) computed

theorem accepted {Memory : Type} (ctx : Context) (choose : Scheduler Memory) (fuel : ℕ) (memory : Memory) (world : World)
    (work : Prepared) (completion : Completion Memory work.jobs.length)
    (executed : (run (NativeGoldBatchPcsProgram.program ctx choose fuel memory) world).run.1 = .completed work completion)
    (parent : Transcript) (success : completion.status = .accepted parent) (domain : Domain ctx) : Extends ctx.parent parent := by
  have origin := NativeGoldBatchPcsProgram.completed_origin ctx choose fuel memory world work completion executed
  rw [(NativeGoldBatchPcsProgram.accepted_flags ctx choose fuel memory world work completion executed parent success).2.2]
  exact prepared ctx world work origin.prepared domain
theorem accepted_avoiding {Memory : Type} (ctx : Context) (choose : Scheduler Memory) (fuel : ℕ)
    (memory : Memory) (world : World) (work : Prepared) (completion : Completion Memory work.jobs.length)
    (executed : (run (NativeGoldBatchPcsProgram.program ctx choose fuel memory) world).run.1 = .completed work completion)
    (parent : Transcript) (success : completion.status = .accepted parent) (domain : Domain ctx)
    (marker : TranscriptFrame.Frame) (safe : Marker marker) : AvoidingExtension marker ctx.parent parent := by
  have origin := NativeGoldBatchPcsProgram.completed_origin ctx choose fuel memory world work completion executed
  rw [(NativeGoldBatchPcsProgram.accepted_flags ctx choose fuel memory world work completion executed parent success).2.2]
  exact prepared_avoiding ctx world work origin.prepared domain marker safe
end
end FormalProof4FHE.HasteBoots.NativeGoldBatchTranscriptExtension
