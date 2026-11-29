module
public import FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize
public import FormalProof4FHE.HasteBoots.NativeGoldPcsTranscriptExtension
@[expose] public section

/-! Actual checked single-opening execution supplies both message domains
for small original parameters. Response lengths come from the native opening
checks and computed geometry, rather than a future proof-size certificate.
These are transcript bounds; no verifier work is charged to the attacker. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames
open NativeGoldPcsExecution (Context)
open NativeGoldPcsWorkers (Prepared)
open NativeGoldBlockCode (description)
open NativeTranscript (Transcript)
open NativeTranscriptExtension (Extends)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem prepared_checks (ctx : Context) (world : World) (work : Prepared)
    (executed : (run ctx.prefix world).run.1 = .prepared work) :
    NativeBrakedownParameters.build description ctx.parameters = some work.geometry ∧
      NativeGoldPcsOpening.check work.geometry ctx.parameters.queries ctx.opening = true ∧
      NativeGoldPcsBinding.check ctx.parameters ctx.query ctx.claimed = true := by
  obtain ⟨geometry,state,weights,sample,planRoot,test,evaluation,jobs,encoded,_,rfl⟩ :=
    NativeGoldPcsWorkers.prepared_origin ctx.tables ctx.parameters ctx.transcript ctx.root ctx.query ctx.claimed ctx.opening ctx.fieldFuel world work executed
  have original := (NativeGoldPcsEncoding.encoded_origin ctx.tables ctx.parameters ctx.transcript ctx.root ctx.query ctx.claimed ctx.opening
    ctx.fieldFuel world geometry state weights sample planRoot test evaluation encoded).1
  obtain ⟨next,sampling,_,_,_⟩ := NativeGoldPcsColumns.columns_origin description ctx.parameters ctx.transcript ctx.root ctx.query ctx.claimed
    ctx.opening ctx.fieldFuel world geometry state weights sample original
  obtain ⟨built,shape,bound,accepted,_⟩ := NativeGoldPcsPrelude.sampling_origin description ctx.parameters ctx.transcript ctx.root ctx.query ctx.claimed
    ctx.opening ctx.fieldFuel world geometry (.finished state next) sampling
  exact ⟨built,shape,NativeGoldPcsBinding.bound_check description.row ctx.parameters ctx.transcript ctx.root ctx.query ctx.claimed world bound accepted⟩

theorem response_length (ctx : Context) (geometry : NativeBrakedownParameters.Geometry)
    (built : NativeBrakedownParameters.build description ctx.parameters = some geometry)
    (checked : NativeGoldPcsOpening.check geometry ctx.parameters.queries ctx.opening = true)
    (width : ctx.parameters.width.val ≤ 4) (arity : ctx.parameters.numVariables.val ≤ 21) :
    (NativeGoldPcsWire.responses ctx.opening.test ctx.opening.evaluation).length ≤ 18*(4*2^21+1) := by
  have sizes := NativeBrakedownParameters.computed_sizes description ctx.parameters geometry built
  have shape := (NativeGoldPcsOpening.check_iff geometry ctx.parameters.queries ctx.opening).mp checked
  have power : 2^(ctx.parameters.numVariables.val-ctx.parameters.leftVariables.val) ≤ 2^21 :=
    Nat.pow_le_pow_right (by decide) ((Nat.sub_le _ _).trans arity)
  have words : geometry.responseWords ≤ 4*2^21 := by
    rw [sizes.2.2.2.2.2.2.1,sizes.1]
    exact Nat.mul_le_mul width power
  have test := CheckedPcsMetadataSize.row_length ctx.opening.test
  have evaluation := CheckedPcsMetadataSize.row_length ctx.opening.evaluation
  rw [shape.test] at test
  rw [shape.evaluation] at evaluation
  change (NativeLookupRequestWire.rowCodec.encode ctx.opening.test ++ NativeLookupRequestWire.rowCodec.encode ctx.opening.evaluation).length ≤ _
  rw [List.length_append]
  omega

theorem prepared_domain (ctx : Context) (world : World) (work : Prepared)
    (executed : (run ctx.prefix world).run.1 = .prepared work)
    (width : ctx.parameters.width.val ≤ 4) (arity : ctx.parameters.numVariables.val ≤ 21) :
    NativeGoldPcsTranscriptExtension.Domain ctx := by
  have checked := prepared_checks ctx world work executed
  have bound := NativeBrakedownParameters.build_spec description ctx.parameters work.geometry checked.1
  constructor
  · exact lt_of_le_of_lt (CheckedPcsMetadataSize.opening_length ctx.parameters ctx.root ctx.query ctx.claimed width bound.basic.2.2.1 checked.2.2)
      (by decide +kernel : 20530 < TranscriptFrame.lengthLimit)
  · exact lt_of_le_of_lt (response_length ctx work.geometry checked.1 checked.2.1 width arity)
      (by decide +kernel : 18*(4*2^21+1) < TranscriptFrame.lengthLimit)

theorem prepared_extension (ctx : Context) (world : World) (work : Prepared)
    (executed : (run ctx.prefix world).run.1 = .prepared work)
    (width : ctx.parameters.width.val ≤ 4) (arity : ctx.parameters.numVariables.val ≤ 21) :
    Extends ctx.transcript work.transcript :=
  NativeGoldPcsTranscriptExtension.prepared ctx world work executed (prepared_domain ctx world work executed width arity)

theorem accepted_extension {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (fuel : ℕ) (memory : Memory) (world : World) (work : Prepared)
    (completion : NativeGoldPcsAcceptance.Completion Memory work.jobs.length)
    (executed : (run (NativeGoldPcsProgram.program ctx choose fuel memory) world).run.1 = .completed work completion)
    (next : Transcript) (accepted : completion.status = .accepted next)
    (width : ctx.parameters.width.val ≤ 4) (arity : ctx.parameters.numVariables.val ≤ 21) :
    Extends ctx.transcript next := by
  have original := NativeGoldPcsProgram.completed_origin ctx choose fuel memory world work completion executed
  exact NativeGoldPcsTranscriptExtension.accepted ctx choose fuel memory world work completion executed next accepted
    (prepared_domain ctx world work original.prepared width arity)

end
end FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames
