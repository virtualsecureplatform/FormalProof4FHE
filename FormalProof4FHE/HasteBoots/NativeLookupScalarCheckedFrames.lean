module
public import FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds
public import FormalProof4FHE.HasteBoots.ScalarReceiptFrames
public import FormalProof4FHE.HasteBoots.NativeTranscriptFraming
@[expose] public section

/-! Successful original lookup execution determines scalar job counts,
metadata, roots and checked round domains. A numeric bound on the original
requests' total repetitions suffices; no serialized-proof domain is used. -/
namespace FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames
open NativePrefixCodec (Vector)
open NativeBrakedownContext (RowDescription Parameters)
open NativeSharedLookupParent (Oracle models)
open NativeLookupRequestWire (Request)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
open NativeSharedLookupBody (Bound)
open LookupExecutionOrigin (Origin childStart)
open NativeTranscriptFraming (Framed)
noncomputable section

def repetitions (requests : Vector Request) : ℕ :=
  (requests.val.map (fun request => request.config.repetitions.val)).sum

variable {C S B : Type} {row : RowDescription C} {registry : Vector (Oracle C)} {helper : Parameters C}
  {parent : Transcript} {requests : Vector Request} {proof : NativeSharedLookupProofData.Proof S B}
  {lookupFuel equalityFuel scalarFuel : ℕ} {world : World} {result : Bound}

theorem job_count (origin : Origin row registry helper parent requests proof lookupFuel equalityFuel scalarFuel world result) :
    origin.ready.jobs.length = repetitions requests := by
  have contract := NativeSharedLookupPrelude.protocol_contract requests.property.le (models requests) origin.geometry.geometry.1
    proof.values.multiplicities proof.values.roots proof.roots.property 7 lookupFuel equalityFuel
    (childStart row registry helper parent requests proof world) world origin.ready origin.prepared
  have shape := NativeSharedLookupProofShape.check_spec _ _ _ _ _ origin.shape
  have geometry := NativeSharedLookupPreflight.preflight_spec _ _ _ _ origin.preflight
  calc
    origin.ready.jobs.length = origin.geometry.repetitions.val := contract.rootCount.symm.trans shape.roots
    _ = repetitions requests := by
      simpa only [repetitions,NativeSharedLookupParent.models_list,List.map_map,Function.comp_def,
        NativeLookupRequestWire.Request.toModel] using geometry.repetitions

theorem statement_small (origin : Origin row registry helper parent requests proof lookupFuel equalityFuel scalarFuel world result)
    (budget : repetitions requests ≤ 2^20) : NativeScalarCheckedFrameBounds.Small origin.ready.statement := by
  have contract := NativeSharedLookupPrelude.protocol_contract requests.property.le (models requests) origin.geometry.geometry.1
    proof.values.multiplicities proof.values.roots proof.roots.property 7 lookupFuel equalityFuel
    (childStart row registry helper parent requests proof world) world origin.ready origin.prepared
  have spec := NativeSharedLookupStatement.build_spec _ _ _ _ _ contract.built
  have arityBound := (NativeSharedLookupPreflight.geometry_bounds _ _ _ _ origin.preflight).1
  refine ⟨?_,?_⟩
  · rw [contract.dimensions.1,contract.dimensions.2,job_count origin]
    omega
  · intro info member
    rw [spec.1] at member
    exact ⟨CheckedScalarStatementSize.infos_small _ _ info member,by
      rw [NativeSharedLookupStatement.infos_numVariables _ _ info member]
      exact arityBound⟩

theorem roots_fit (origin : Origin row registry helper parent requests proof lookupFuel equalityFuel scalarFuel world result)
    (budget : repetitions requests ≤ 2^20) :
    (NativeRootMessage.encode proof.roots.val proof.roots.property).length < TranscriptFrame.lengthLimit := by
  have contract := NativeSharedLookupPrelude.protocol_contract requests.property.le (models requests) origin.geometry.geometry.1
    proof.values.multiplicities proof.values.roots proof.roots.property 7 lookupFuel equalityFuel
    (childStart row registry helper parent requests proof world) world origin.ready origin.prepared
  have rootCount : proof.roots.val.length = origin.ready.jobs.length := contract.rootCount
  have count : proof.roots.val.length ≤ 2^20 := by rw [rootCount,job_count origin]; exact budget
  have header := NativeUsizeMessage.encode_length (⟨proof.roots.val.length,proof.roots.property⟩ : NativeUsizeMessage.Usize)
  rw [NativeRootMessage.encode_length]
  exact lt_of_le_of_lt (show (NativeUsizeMessage.encode ⟨proof.roots.val.length,proof.roots.property⟩).length+64*proof.roots.val.length ≤ 9+64*2^20 by omega)
    (by decide +kernel : 9+64*2^20 < TranscriptFrame.lengthLimit)

theorem domains (origin : Origin row registry helper parent requests proof lookupFuel equalityFuel scalarFuel world result)
    (budget : repetitions requests ≤ 2^20) :
    (NativeRootMessage.encode proof.roots.val proof.roots.property).length < TranscriptFrame.lengthLimit ∧
      (NativeScalarBatchWire.statementCodec.encode origin.ready.statement).length < TranscriptFrame.lengthLimit ∧
      NativeScalarTranscriptExtension.RoundDomain proof.algebra := by
  obtain ⟨bound,_,checked,_⟩ := NativeSharedLookupBody.finished_preflight _ _ _ _ _ _ origin.scalar
  have accepted := (NativeScalarBatchPreflight.beginVerify_ok_iff _ bound _ _).mp checked
  obtain ⟨_,_,counts,_⟩ := NativeScalarBatchPreflight.dimensions_success _ accepted.2.1
  have small := statement_small origin budget
  exact ⟨roots_fit origin budget,
    lt_of_le_of_lt (NativeScalarCheckedFrameBounds.statement_size _ small counts)
      (by decide +kernel : 18+30*2^21 < TranscriptFrame.lengthLimit),
    NativeScalarCheckedFrameBounds.round_domain _ _ small accepted.1⟩

theorem scalar_headers (origin : Origin row registry helper parent requests proof lookupFuel equalityFuel scalarFuel world result)
    (budget : repetitions requests ≤ 2^20) :
    let machine := (NativeScalarBatchVerifier.execute origin.ready.statement proof.algebra scalarFuel
      (NativeScalarBatchVerifier.initial origin.ready.equality.transcript origin.ready.statement proof.algebra) world).1
    let seed := InputIndexedOracle.block world (NativeForkAncestry.seedInput
      (NativeSharedLookupChild.prepare (OracleProgram.run (NativeSharedLookupParent.prepare row registry helper parent requests) world).run.1.1
        proof.multiplicities) NativeSharedLookupChild.childLabel NativeSharedLookupChild.childContext) 0 64
    NativeChildSeedView.HasHeader machine.state.transcript
      (OracleProgram.run (NativeSharedLookupParent.prepare row registry helper parent requests) world).run.1.1.profile NativeSharedLookupChild.childLabel NativeSharedLookupChild.childContext seed ∧
      ∀ entry ∈ machine.completed, NativeChildSeedView.HasHeader entry.coefficients.phase.pending
        (OracleProgram.run (NativeSharedLookupParent.prepare row registry helper parent requests) world).run.1.1.profile
        NativeSharedLookupChild.childLabel NativeSharedLookupChild.childContext seed := by
  have earlier := NativeLookupTranscriptExtension.ready_extends requests.property.le (models requests) origin.geometry.geometry.1
    proof.values.multiplicities proof.values.roots proof.roots.property 7 lookupFuel equalityFuel
    (childStart row registry helper parent requests proof world) world origin.ready origin.prepared
    (by decide +kernel) (roots_fit origin budget)
  have header := earlier.header (NativeForkAncestry.start_header world
    (OracleProgram.run (NativeSharedLookupParent.prepare row registry helper parent requests) world).run.1.1 proof.multiplicities)
  have scalar := NativeScalarCheckedFrameBounds.verify origin.ready.equality.transcript origin.ready.statement proof.algebra scalarFuel world
    (statement_small origin budget)
  rw [NativeScalarBatchVerifier.verifyPrefix,NativeScalarBatchVerifier.run_steps] at scalar
  exact ⟨scalar.1.header header,fun entry member => (scalar.2.2 entry member).1.header header⟩

theorem scalar_framed (origin : Origin row registry helper parent requests proof lookupFuel equalityFuel scalarFuel world result)
    (budget : repetitions requests ≤ 2^20) :
    let machine := (NativeScalarBatchVerifier.execute origin.ready.statement proof.algebra scalarFuel
      (NativeScalarBatchVerifier.initial origin.ready.equality.transcript origin.ready.statement proof.algebra) world).1
    Framed machine.state.transcript ∧ ∀ entry ∈ machine.completed, Framed entry.coefficients.phase.pending := by
  have headers := scalar_headers origin budget
  obtain ⟨suffix,valid,bytes⟩ := headers.1
  refine ⟨⟨_,bytes,valid⟩,?_⟩
  intro entry member
  obtain ⟨suffix,valid,bytes⟩ := headers.2 entry member
  exact ⟨_,bytes,valid⟩

end
end FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames
