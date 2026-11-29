module
public import FormalProof4FHE.HasteBoots.CheckedBatchMetadataSize
public import FormalProof4FHE.HasteBoots.NativeGoldBatchTranscriptExtension
@[expose] public section

/-! The original successful batch prefix supplies message domains from its
binding and opening-shape checks. Small parameter and query counts are later
derived from the original caller; no response-size certificate is assumed. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames
open NativeGoldBatchPcsProgram (Context Prepared)
open NativeGoldBlockCode (description)
open NativeTranscriptExtension (Extends)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem group_count (left : ℕ) (queries : NativePrefixCodec.Vector NativeGoldPcsWire.Query) :
    NativeGoldQueryGroups.groupCount left queries ≤ queries.val.length := by
  have step (representatives : List NativeGoldQueryGroups.Key) (key : NativeGoldQueryGroups.Key) :
      (BatchGrouping.step representatives key).1.length ≤ representatives.length+1 := by
    dsimp only [BatchGrouping.step]
    split_ifs <;> simp
  have bound (representatives keys : List NativeGoldQueryGroups.Key) :
      (BatchGrouping.run representatives keys).1.length ≤ representatives.length+keys.length := by
    induction keys generalizing representatives with
    | nil => simp [BatchGrouping.run]
    | cons key rest ih =>
      have later := ih (BatchGrouping.step representatives key).1
      have first := step representatives key
      change (BatchGrouping.run (BatchGrouping.step representatives key).1 rest).1.length ≤ _
      simp only [List.length_cons]
      omega
  simpa only [NativeGoldQueryGroups.groupCount,BatchGrouping.compute,NativeGoldQueryGroups.keys,
    List.length_map,List.length_nil,Nat.zero_add] using bound [] (NativeGoldQueryGroups.keys left queries)

theorem prepared_checks (ctx : Context) (world : World) (work : Prepared)
    (executed : (run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work) :
    NativeBrakedownParameters.build description ctx.parameters = some work.geometry ∧
      NativeGoldBatchOpening.check work.geometry ctx.parameters.queries
        (NativeGoldQueryGroups.groupCount ctx.parameters.leftVariables.val ctx.queries) ctx.opening = true ∧
      NativeGoldBatchBinding.check ctx.parameters ctx.queries ctx.values = true := by
  obtain ⟨geometry,binding,state,weights,sample,planRoot,test,evaluations,jobs,prior,_,_,_,_,rfl⟩ :=
    NativeGoldBatchPcsProgram.prepared_origin ctx world work executed
  obtain ⟨next,prelude,_,_,_⟩ := NativeGoldBatchColumns.columns_origin description ctx.parameters ctx.parent ctx.root ctx.queries ctx.values
    ctx.opening ctx.fieldFuel world geometry binding state weights sample prior
  obtain ⟨built,bound,shape,_⟩ := NativeGoldBatchPrelude.sampling_origin description ctx.parameters ctx.parent ctx.root ctx.queries ctx.values
    ctx.opening ctx.fieldFuel world geometry binding (.finished state next) prelude
  obtain ⟨checked,digest,_,same,_⟩ := NativeGoldBatchBinding.bound_origin description.row ctx.parameters ctx.parent ctx.root ctx.queries ctx.values world binding bound
  rw [congrArg NativeGoldBatchBinding.Bound.queries same] at shape
  exact ⟨built,shape,checked⟩

theorem metadata_length (ctx : Context) (width : ctx.parameters.width.val ≤ 4)
    (numVars : ctx.parameters.numVariables.val < 64)
    (checked : NativeGoldBatchBinding.check ctx.parameters ctx.queries ctx.values = true) :
    128+(NativeGoldBatchBinding.queriesCodec.encode ctx.queries).length+
      (NativeGoldBatchBinding.valuesCodec.encode ctx.values).length ≤ 146+20466*ctx.queries.val.length := by
  obtain ⟨_,count,paired⟩ := (NativeGoldBatchBinding.check_iff ctx.parameters ctx.queries ctx.values).mp checked
  have bodies := CheckedBatchMetadataSize.bodies_length ctx.parameters ctx.queries.val ctx.values.val width numVars paired
  have queryHeader := NativeUsizeMessage.encode_length (⟨ctx.queries.val.length,ctx.queries.property⟩ : NativeUsizeMessage.Usize)
  have valueHeader := NativeUsizeMessage.encode_length (⟨ctx.values.val.length,ctx.values.property⟩ : NativeUsizeMessage.Usize)
  change 128+(NativeUsizeMessage.encode ⟨ctx.queries.val.length,ctx.queries.property⟩ ++ ctx.queries.val.flatMap NativeGoldPcsWire.queryCodec.encode).length+
    (NativeUsizeMessage.encode ⟨ctx.values.val.length,ctx.values.property⟩ ++ ctx.values.val.flatMap NativeLookupRequestWire.rowCodec.encode).length ≤ _
  simp only [List.length_append]
  omega

theorem response_length (ctx : Context) (geometry : NativeBrakedownParameters.Geometry)
    (built : NativeBrakedownParameters.build description ctx.parameters = some geometry)
    (checked : NativeGoldBatchOpening.check geometry ctx.parameters.queries
      (NativeGoldQueryGroups.groupCount ctx.parameters.leftVariables.val ctx.queries) ctx.opening = true)
    (width : ctx.parameters.width.val ≤ 4) (arity : ctx.parameters.numVariables.val ≤ 21)
    (count : ctx.queries.val.length ≤ 2^21) :
    (NativeLookupRequestWire.rowCodec.encode ctx.opening.test ++
      (NativePrefixCodec.vector NativeLookupRequestWire.rowCodec).encode ctx.opening.evaluations).length ≤
        9+9*(4*2^21+1)*(2^21+1) := by
  have sizes := NativeBrakedownParameters.computed_sizes description ctx.parameters geometry built
  have shape := (NativeGoldBatchOpening.check_iff _ _ _ _).mp checked
  have power : 2^(ctx.parameters.numVariables.val-ctx.parameters.leftVariables.val) ≤ 2^21 :=
    Nat.pow_le_pow_right (by decide) ((Nat.sub_le _ _).trans arity)
  have words : geometry.responseWords ≤ 4*2^21 := by
    rw [sizes.2.2.2.2.2.2.1,sizes.1]
    exact Nat.mul_le_mul width power
  have test := CheckedPcsMetadataSize.row_length ctx.opening.test
  rw [shape.test] at test
  have body := CheckedPcsMetadataSize.flatMap_length_le NativeLookupRequestWire.rowCodec.encode
    ctx.opening.evaluations.val (9*(4*2^21+1)) (by
      intro evaluation member
      have row := CheckedPcsMetadataSize.row_length evaluation
      rw [shape.evaluations evaluation member] at row
      omega)
  have groups := (group_count ctx.parameters.leftVariables.val ctx.queries).trans count
  have rows : ctx.opening.evaluations.val.length ≤ 2^21 := shape.groups.le.trans groups
  have total := Nat.mul_le_mul_left (9*(4*2^21+1)) rows
  have header := NativeUsizeMessage.encode_length
    (⟨ctx.opening.evaluations.val.length,ctx.opening.evaluations.property⟩ : NativeUsizeMessage.Usize)
  change (NativeLookupRequestWire.rowCodec.encode ctx.opening.test ++
    (NativeUsizeMessage.encode ⟨ctx.opening.evaluations.val.length,ctx.opening.evaluations.property⟩ ++
      ctx.opening.evaluations.val.flatMap NativeLookupRequestWire.rowCodec.encode)).length ≤ _
  simp only [List.length_append]
  omega

theorem prepared_domain (ctx : Context) (world : World) (work : Prepared)
    (executed : (run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (width : ctx.parameters.width.val ≤ 4) (arity : ctx.parameters.numVariables.val ≤ 21)
    (count : ctx.queries.val.length ≤ 2^21) : NativeGoldBatchTranscriptExtension.Domain ctx := by
  have checked := prepared_checks ctx world work executed
  have basic := (NativeBrakedownParameters.build_spec description ctx.parameters work.geometry checked.1).basic.2.2.1
  constructor
  · exact lt_of_le_of_lt ((metadata_length ctx width basic checked.2.2).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 20466 count) 146))
      (by decide +kernel : 146+20466*2^21 < TranscriptFrame.lengthLimit)
  · exact lt_of_le_of_lt (response_length ctx work.geometry checked.1 checked.2.1 width arity count)
      (by decide +kernel : 9+9*(4*2^21+1)*(2^21+1) < TranscriptFrame.lengthLimit)

theorem prepared_extension (ctx : Context) (world : World) (work : Prepared)
    (executed : (run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (width : ctx.parameters.width.val ≤ 4) (arity : ctx.parameters.numVariables.val ≤ 21)
    (count : ctx.queries.val.length ≤ 2^21) : Extends ctx.parent work.sample.transcript :=
  NativeGoldBatchTranscriptExtension.prepared ctx world work executed (prepared_domain ctx world work executed width arity count)

theorem accepted_extension {Memory : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler Memory)
    (fuel : ℕ) (memory : Memory) (world : World) (work : Prepared)
    (completion : NativeGoldBatchPcsProgram.Completion Memory work.jobs.length)
    (executed : (run (NativeGoldBatchPcsProgram.program ctx choose fuel memory) world).run.1 = .completed work completion)
    (next : NativeTranscript.Transcript) (accepted : completion.status = .accepted next)
    (width : ctx.parameters.width.val ≤ 4) (arity : ctx.parameters.numVariables.val ≤ 21)
    (count : ctx.queries.val.length ≤ 2^21) : Extends ctx.parent next := by
  have original := NativeGoldBatchPcsProgram.completed_origin ctx choose fuel memory world work completion executed
  exact NativeGoldBatchTranscriptExtension.accepted ctx choose fuel memory world work completion executed next accepted
    (prepared_domain ctx world work original.prepared width arity count)

theorem accepted_avoiding {Memory : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler Memory)
    (fuel : ℕ) (memory : Memory) (world : World) (work : Prepared)
    (completion : NativeGoldBatchPcsProgram.Completion Memory work.jobs.length)
    (executed : (run (NativeGoldBatchPcsProgram.program ctx choose fuel memory) world).run.1 = .completed work completion)
    (next : NativeTranscript.Transcript) (accepted : completion.status = .accepted next)
    (width : ctx.parameters.width.val ≤ 4) (arity : ctx.parameters.numVariables.val ≤ 21)
    (count : ctx.queries.val.length ≤ 2^21) (marker : TranscriptFrame.Frame)
    (safe : NativeGoldBatchTranscriptExtension.Marker marker) :
    NativeTranscriptFraming.AvoidingExtension marker ctx.parent next := by
  have original := NativeGoldBatchPcsProgram.completed_origin ctx choose fuel memory world work completion executed
  exact NativeGoldBatchTranscriptExtension.accepted_avoiding ctx choose fuel memory world work completion executed next accepted
    (prepared_domain ctx world work original.prepared width arity count) marker safe

end
end FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames
