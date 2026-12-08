module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningCost
import all Init.Data.String.Defs
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume
open InputIndexedOracle (World)
open NativeTranscript (Transcript)
open OracleProgram (run)
noncomputable section

/-- An accepted batch PCS call retains the ordered index draws and the bound
response packet. Field retries leave the completed transcript length fixed. -/
theorem accepted_batch_growth {M : Type} (ctx : NativeGoldBatchPcsProgram.Context)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (fuel : ℕ) (mem : M) (w : World)
    (work : NativeGoldBatchPcsProgram.Prepared) (completion : NativeGoldBatchPcsProgram.Completion M work.jobs.length)
    (done : (run (NativeGoldBatchPcsProgram.program ctx choose fuel mem) w).run.1 = .completed work completion)
    (after : Transcript) (accepted : completion.status = .accepted after) :
    after.input.length ≤ ctx.parent.input.length+(NativeGoldBatchBinding.queriesCodec.encode ctx.queries).length+
      (NativeGoldBatchBinding.valuesCodec.encode ctx.values).length+(NativeGoldBatchOpening.codec.encode ctx.opening).length+
      8*ctx.parameters.queries.val+720 := by
  have prepared := (NativeGoldBatchPcsProgram.completed_origin ctx choose fuel mem w work completion done).prepared
  rw [(NativeGoldBatchPcsProgram.accepted_flags ctx choose fuel mem w work completion done after accepted).2.2]
  obtain ⟨g,b,state,weights,sample,_,_,_,_,columns,_,_,_,_,rfl⟩ :=
    NativeGoldBatchPcsProgram.prepared_origin ctx w work prepared
  obtain ⟨next,prelude,_,drawn,_⟩ := NativeGoldBatchColumns.columns_origin NativeGoldBlockCode.description ctx.parameters
    ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel w g b state weights sample columns
  obtain ⟨_,bound,_,sampled⟩ := NativeGoldBatchPrelude.sampling_origin NativeGoldBlockCode.description ctx.parameters
    ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel w g b (.finished state next) prelude
  have start := (batch_binding_limits NativeGoldBlockCode.description ctx.parameters ctx.parent ctx.root ctx.queries ctx.values w).2 b bound
  have field := prime_finished_size b.parent NativeGoldBatchPrelude.randomLabel g.randomCount ctx.fieldFuel w state next sampled
  let msg := NativeLookupRequestWire.rowCodec.encode ctx.opening.test ++
    (NativePrefixCodec.vector NativeLookupRequestWire.rowCodec).encode ctx.opening.evaluations
  have bytes : msg.length ≤ (NativeGoldBatchOpening.codec.encode ctx.opening).length := by
    simp only [msg,NativeGoldBatchOpening.encode,List.length_append]
    omega
  have key := index_size next (NativeTranscript.utf8 "mw batch linear responses") msg NativeGoldBatchColumns.label
    (NativeGoldBlockCode.description.row.blocks ctx.parameters.code) ctx.parameters.queries
  have finish := index_transcript_size _ _ _ _ _ _ drawn
  change _ = (NativeTranscript.requestInput (NativeIndexRequest.prepare (NativeGoldBatchOpening.bindResponses next ctx.opening)
    (NativeGoldBlockCode.description.row.blocks ctx.parameters.code)) NativeGoldBatchColumns.label (ctx.parameters.queries.val*8)).length+17+
      NativeGoldBatchColumns.label.length+ctx.parameters.queries.val*8 at finish
  rw [show (NativeGoldBatchOpening.bindResponses next ctx.opening) =
    NativeTranscript.appendBytes next (NativeTranscript.utf8 "mw batch linear responses") msg from rfl,key] at finish
  have labels : (NativeTranscript.utf8 "mw batch linear responses").length + 2*NativeGoldBatchColumns.label.length +
      2*NativeGoldBatchPrelude.randomLabel.length ≤ 140 := by decide +kernel
  change sample.transcript.input.length ≤ _
  omega

open NativeGoldBatchPcsProgram (Context)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open ConstructedGoldPbsExternalVerifier (observationWork)

private theorem claim_bytes (ctx : Context) (width : ctx.parameters.width.val ≤ 4)
    (arity : ctx.parameters.numVariables.val ≤ 19) (count : ℕ) (size : ctx.queries.val.length ≤ count)
    (checked : NativeGoldBatchBinding.check ctx.parameters ctx.queries ctx.values = true) :
    (NativeGoldBatchBinding.queriesCodec.encode ctx.queries).length+
      (NativeGoldBatchBinding.valuesCodec.encode ctx.values).length ≤ 6210*count+18 := by
  obtain ⟨_,same,paired⟩ := (NativeGoldBatchBinding.check_iff _ _ _).mp checked
  have bodies (qs : List NativeGoldPcsWire.Query) (vs : List NativeLookupRequestWire.Row)
      (valid : List.Forall₂ (fun q v => NativeGoldPcsBinding.check ctx.parameters q v = true) qs vs) :
      (qs.flatMap NativeGoldPcsWire.queryCodec.encode).length + (vs.flatMap NativeLookupRequestWire.rowCodec.encode).length ≤
        6210*qs.length := by
    induction valid with
    | nil => exact Nat.le_refl _
    | @cons q v qs vs ok _ ih =>
      obtain ⟨len,row,matrices⟩ := (NativeGoldPcsBinding.check_iff _ _ _).mp ok
      have querySize := CheckedPcsMetadataSize.query_length q _ width matrices
      have valueSize := CheckedPcsMetadataSize.row_length v
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      omega
  have qs := NativeUsizeMessage.encode_length (⟨ctx.queries.val.length,ctx.queries.property⟩ : NativeUsizeMessage.Usize)
  have vs := NativeUsizeMessage.encode_length (⟨ctx.values.val.length,ctx.values.property⟩ : NativeUsizeMessage.Usize)
  have data := bodies _ _ paired
  change (NativeUsizeMessage.encode _ ++ ctx.queries.val.flatMap _).length+(NativeUsizeMessage.encode _ ++ ctx.values.val.flatMap _).length ≤ _
  simp only [List.length_append]
  omega

private theorem invalid_batch {M : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (fuel : ℕ) (mem : M) (w : World) (invalid : NativeGoldBatchBinding.check ctx.parameters ctx.queries ctx.values ≠ true) :
    (run (NativeGoldBatchPcsProgram.program ctx choose fuel mem) w).run.2 = [] := by
  have rejected := NativeGoldBatchBinding.rejected NativeGoldBlockCode.description.row ctx.parameters ctx.parent ctx.root ctx.queries ctx.values w invalid
  simp only [NativeGoldBatchPcsProgram.program,OracleProgram.run_bind,ObservationReplay.run_bind,
    NativeGoldBatchPcsProgram.run_prepareProgram,NativeGoldBatchColumns.run_protocol,NativeGoldBatchPrelude.run_protocol]
  cases NativeBrakedownParameters.build NativeGoldBlockCode.description ctx.parameters <;> simp only [rejected] <;> rfl

/-- Price an ordered source batch using its number of structured queries. The nineteen-variable
geometry holds for the transform and the accumulator families. -/
theorem batch_cost_for_queries {M : Type} (bundle : ClassicalGoldRoleBundle.Bundle) (role : ClassicalGoldRoleBundle.Stage)
    (ctx : Context) (retained : ctx.parameters = ClassicalGoldRoleBundle.parameters bundle role)
    (width : ctx.parameters.width.val ≤ 4) (arity : ctx.parameters.numVariables.val ≤ 19) (count : ℕ) (size : ctx.queries.val.length ≤ count)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (quiet : ∀ p ws m w, (run (choose p ws m) w).run.2 = [])
    (fuel : ℕ) (mem : M) (w : World) :
    let bytes := (NativeGoldBatchOpening.codec.encode ctx.opening).length
    let log := (run (NativeGoldBatchPcsProgram.program ctx choose fuel mem) w).run.2
    ¬Slow log w → log.length ≤ 5*bytes+14 ∧ observationWork log ≤ 9844*(ctx.parent.input.length+(6210*count+451))+5*bytes := by
  intro bytes log safe
  by_cases ok : NativeGoldBatchBinding.check ctx.parameters ctx.queries ctx.values = true
  · have claim := claim_bytes ctx width arity count size ok
    have volume := calibrated_batch_volume bundle role ctx retained choose quiet fuel mem w safe
    have reads := ConstructedGoldPbsExternalOpeningCost.batch_opening_count ctx choose quiet fuel mem w safe
    refine ⟨ConstructedGoldPbsExternalOpeningCost.width_four_price _ _ _ width reads,?_⟩
    apply volume.trans
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    omega
  · have empty : log = [] := invalid_batch ctx choose fuel mem w ok
    rw [empty]
    exact ⟨Nat.zero_le _,Nat.zero_le _⟩

theorem batch_growth_for_queries {M : Type} (ctx : Context) (width : ctx.parameters.width.val ≤ 4)
    (arity : ctx.parameters.numVariables.val ≤ 19) (count : ℕ) (size : ctx.queries.val.length ≤ count)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (fuel : ℕ) (mem : M) (w : World)
    (work : NativeGoldBatchPcsProgram.Prepared) (completion : NativeGoldBatchPcsProgram.Completion M work.jobs.length)
    (done : (run (NativeGoldBatchPcsProgram.program ctx choose fuel mem) w).run.1 = .completed work completion)
    (after : Transcript) (accepted : completion.status = .accepted after) :
    after.input.length ≤ ctx.parent.input.length+(NativeGoldBatchOpening.codec.encode ctx.opening).length+8*ctx.parameters.queries.val+(6210*count+738) := by
  have checked := (CheckedBatchMetadataSize.completed_checks ctx choose fuel mem w work completion done).2
  have claims := claim_bytes ctx width arity count size checked
  apply (accepted_batch_growth ctx choose fuel mem w work completion done after accepted).trans
  clear checked done accepted
  omega

/-- One of the transform's four-query batch calls, including a failure
before the binding and a suspension partway through Merkle verification. -/
theorem ntt_batch_cost {M : Type} (bundle : ClassicalGoldRoleBundle.Bundle) (role : ClassicalGoldRoleBundle.Stage)
    (ctx : Context) (retained : ctx.parameters = ClassicalGoldRoleBundle.parameters bundle role)
    (width : ctx.parameters.width.val ≤ 4) (arity : ctx.parameters.numVariables.val ≤ 19) (count : ctx.queries.val.length ≤ 4)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (quiet : ∀ p ws m w, (run (choose p ws m) w).run.2 = [])
    (fuel : ℕ) (mem : M) (w : World) :
    let bytes := (NativeGoldBatchOpening.codec.encode ctx.opening).length
    let log := (run (NativeGoldBatchPcsProgram.program ctx choose fuel mem) w).run.2
    ¬Slow log w → log.length ≤ 5*bytes+14 ∧ observationWork log ≤ 9844*(ctx.parent.input.length+25291)+5*bytes := by
  exact batch_cost_for_queries bundle role ctx retained width arity 4 count choose quiet fuel mem w

theorem ntt_batch_growth {M : Type} (ctx : Context) (width : ctx.parameters.width.val ≤ 4)
    (arity : ctx.parameters.numVariables.val ≤ 19) (count : ctx.queries.val.length ≤ 4)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (fuel : ℕ) (mem : M) (w : World)
    (work : NativeGoldBatchPcsProgram.Prepared) (completion : NativeGoldBatchPcsProgram.Completion M work.jobs.length)
    (done : (run (NativeGoldBatchPcsProgram.program ctx choose fuel mem) w).run.1 = .completed work completion)
    (after : Transcript) (accepted : completion.status = .accepted after) :
    after.input.length ≤ ctx.parent.input.length+(NativeGoldBatchOpening.codec.encode ctx.opening).length+8*ctx.parameters.queries.val+25578 := by
  exact batch_growth_for_queries ctx width arity 4 count choose fuel mem w work completion done after accepted

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume
