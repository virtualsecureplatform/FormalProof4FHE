module
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorArithmeticKernel
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpeningCoverage
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorFrames
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeGoldAccumulatorReceiptCoverage
open NativeGoldNttRelationOpenings (Call Progress Receipt)
open NativeTranscriptFraming (Framed)
open OracleProgram (run)
noncomputable section

theorem receipt_frames {M : Type} {tables : NativeGoldBlockCode.Tables} {fieldFuel workerFuel : ℕ}
    {choose : NativeGoldBatchPcsProgram.Scheduler M} {world : InputIndexedOracle.World}
    {calls : List Call} {before : Progress M} {result : NativeGoldNttRelationOpenings.Result M}
    {log : List NativeTranscript.Observation}
    (trace : NativeGoldAccumulatorOpenings.Trace tables fieldFuel choose workerFuel world calls before result log)
    (small : ∀ c ∈ calls, c.source.parameters.width.val ≤ 4 ∧ c.source.parameters.numVariables.val ≤ 21 ∧ c.query.val.length ≤ 2^21)
    (framed : Framed before.parent) :
    ∀ after, result = .done after → ∀ r ∈ after.receipts, r ∈ before.receipts ∨ Framed r.before := by
  induction trace with
  | done before => intro after eq r mem; cases eq; exact Or.inl mem
  | stopped => intro after eq; cases eq
  | passed call rest before next outcome observed result later executed advanced tail ih =>
    intro after eq r mem
    obtain ⟨work,completion,parent,outcomeAt,accepted,nextAt⟩ :=
      NativeGoldNttRelationOpenings.advance_spec before call outcome next advanced
    have bounds := small call List.mem_cons_self
    have extension := NativeGoldBatchCheckedFrames.accepted_extension (call.context tables fieldFuel before.parent)
      choose workerFuel before.memory world work completion ((congrArg Prod.fst executed).trans outcomeAt)
      parent accepted bounds.1 bounds.2.1 bounds.2.2
    have nextFramed : Framed next.parent := by rw [nextAt]; exact NativeTranscriptFraming.of_extension framed extension
    rcases ih (fun c h => small c (List.mem_cons_of_mem call h)) nextFramed after eq r mem with old | fresh
    · rw [nextAt] at old
      rcases List.mem_append.mp old with old | added
      · exact Or.inl old
      · cases List.mem_singleton.mp added
        exact Or.inr framed
    · exact Or.inr fresh

/-- Every completed accumulator opening satisfies batch acceptance in the
ambient transcript, including framing and the metadata length check. -/
theorem accepted {M : Type} (ctx : NativeGoldAccumulatorProgram.Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World) (work : NativeGoldAccumulatorProgram.Prepared) (progress : Progress M)
    (computed : (run (NativeGoldAccumulatorProgram.program ctx choose memory) world).run.1 = .verification work (.done progress))
    (history : List NativeTranscript.Observation)
    (observed : (run (NativeGoldAccumulatorProgram.program ctx choose memory) world).run.2.Sublist history)
    (framed : Framed ctx.parent) (polynomial : ctx.shape.polynomialSize.val ≤ 1024)
    (rows : NativeGoldAccumulatorWire.rowVariables ctx.shape ≤ 21)
    (sources : ∀ src ∈ ctx.sources.val, src.parameters.width.val ≤ 4 ∧ src.parameters.numVariables.val ≤ 21)
    (r : Receipt M) (member : r ∈ progress.receipts) :
    let runtime := r.call.context ctx.tables ctx.fieldFuel r.before
    NativeGoldBatchAnySourceRisk.Accepted world history runtime choose ctx.workerFuel r.memory r.work ∧
      (NativeGoldBatchResponseBinding.payload runtime.opening).length < TranscriptFrame.lengthLimit := by
  let runtime := r.call.context ctx.tables ctx.fieldFuel r.before
  have facts := NativeGoldAccumulatorProgram.initialized ctx choose memory world work progress computed
  have checked := facts.receipts r member
  have sub := NativeGoldAccumulatorProgram.initialized_observed ctx choose memory world work progress computed r member
  have prep := (NativeGoldBatchPcsProgram.completed_origin runtime choose ctx.workerFuel r.memory world r.work r.completion checked.1).prepared
  have checks := NativeGoldBatchCheckedFrames.prepared_checks runtime world r.work prep
  have counts : ∀ family ∈ work.queries.packed.val, family.val.length ≤ 2^21 := by
    intro family h
    have size : family.val.length ∈ work.queries.packed.val.map (fun f => f.val.length) := List.mem_map_of_mem (f := fun f => f.val.length) h
    rw [facts.queryCounts] at size
    simp only [List.mem_cons,List.not_mem_nil,or_false] at size
    omega
  have small := NativeGoldAccumulatorTranscriptExtension.calls_small ctx work.queries sources counts
  have hit := List.mem_map_of_mem (f := NativeGoldNttRelationOpenings.Receipt.call) member
  rw [facts.calls] at hit
  obtain ⟨width,arity,num⟩ := small r.call hit
  have bound := NativeGoldAccumulatorTranscriptExtension.binding ctx world work.queries.bound facts.origin.bound polynomial
  have sampled := NativeGoldAccumulatorTranscriptExtension.compression work.queries.bound.first.parameters.width ctx.fieldFuel
    work.queries.bound.first.parameters.numVariables.val ⟨work.queries.bound.parent,[]⟩ world work.queries.compression facts.origin.sampled
  have trace := NativeGoldAccumulatorOpenings.loop_trace ctx.tables ctx.fieldFuel choose ctx.workerFuel
    (NativeGoldAccumulatorProgram.calls ctx work.queries) ⟨work.queries.compression.parent,memory,[]⟩ world
  have rf := (receipt_frames trace small (NativeTranscriptFraming.of_extension framed (bound.trans sampled))
    progress facts.origin.opened r member).resolve_left (by simp)
  obtain ⟨frames,bytes,valid⟩ := rf
  have metadata := NativeGoldBatchCheckedFrames.metadata_length runtime width (lt_of_le_of_lt arity (by decide)) checks.2.2
  have response := NativeGoldBatchCheckedFrames.response_length runtime r.work.geometry checks.1 checks.2.1 width arity num
  have cap : runtime.queries.val.length ≤ 2^21 := num
  exact ⟨⟨⟨frames,bytes,valid,lt_of_le_of_lt metadata (by unfold TranscriptFrame.lengthLimit; omega)⟩,
    r.completion,r.after,checked.1,checked.2,sub.trans observed⟩,lt_of_le_of_lt response (by decide +kernel)⟩

open ConstructedGoldNativeOpening (context)

/-- A false public opening from the standard accumulator triggers batch coverage in the
same ambient verifier history. All framing, source roles and sizes follow from the run. -/
theorem standard_witness {M A : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (ambient : OracleProgram.Program A)
    (observed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.2.Sublist (run ambient world).run.2)
    (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M) (reached : NativeGoldKeySwitchProgram.Reached M)
    (work : NativeGoldKeySwitchExtraction.Work) (progress : NativeGoldRelationOpenings.Progress M)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))))
    (dummy : NativeRootMessage.Digest) (r : Receipt M) (member : r ∈ prior.prior.progress.receipts) :
    let parent := (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator
    let native := ConstructedGoldClassicalAccumulatorEntry.nativeContext parent prior.prior.built prior.prior.radix
    let runtime := r.call.context native.tables native.fieldFuel r.before
    (∃ prepared, ConstructedGoldNativeOpening.PublicWrong ctx.bundle .coefficients runtime dummy world r.work prepared
      (run ambient world).run.2) →
      Nonempty (ClosedByteMachineExecutableSoundness.Witness M dummy
        (PrivateCoinByteAnyProfile.withProfile (ClassicalGoldRoleBundle.target ctx.bundle (ClassicalGoldRoleBundle.roleIndex .coefficients)) r.before.profile).ctx
        (ConstructedGoldArithmeticCalibration.radius .coefficients) world (run ambient world).run.2) := by
  intro parent native runtime wrong
  let orig := ConstructedGoldClassicalStandardEntry.original ctx
  have key := ConstructedGoldClassicalKeySwitchEntry.program_origin orig memory world prior _ computed
  have mono := ConstructedGoldClassicalMonomialEntry.program_origin orig.monomial memory world prior.prior prior.context _ key.1
  have acc := ConstructedGoldClassicalAccumulatorEntry.program_origin parent memory world _ _ _ _ _ _ mono.1
  have frame := (ConstructedGoldClassicalRadixFullFrames.initialized_full orig memory world prior reached _ computed).1
  have dims := ConstructedGoldClassicalAccumulatorEntry.initialized_shape parent memory world _ _ _ _ _ _ mono.1
  have log := (NativeGoldAccumulatorArithmeticMiss.accumulator_observed ctx memory world prior _ computed).trans observed
  obtain ⟨good,fits⟩ := accepted native ctx.batch prior.prior.radix.memory world prior.prior.work prior.prior.progress
    acc.2.2 _ log frame dims.1.le (by change NativeGoldAccumulatorWire.rowVariables prior.prior.built.shape ≤ 21; rw [dims.2.2.2]; decide)
    (ConstructedGoldClassicalAccumulatorFrames.sources parent _ _ acc.2.1) r member
  have facts := NativeGoldAccumulatorProgram.initialized native ctx.batch prior.prior.radix.memory world _ _ acc.2.2
  have hit := List.mem_map_of_mem (f := Receipt.call) member
  rw [facts.calls] at hit
  obtain ⟨entry,atEntry,same⟩ := List.mem_map.mp hit
  have raw := List.mem_map_of_mem (f := Prod.fst) atEntry
  rw [List.zipIdx_map_fst] at raw
  have source := (List.of_mem_zip (List.of_mem_zip (List.of_mem_zip raw).1).1).1
  have src : r.call.source ∈ prior.prior.built.sources.val := by rw [←same]; exact source
  have roles := ConstructedGoldClassicalAccumulatorEntry.build_parameters parent _ _ acc.2.1
  have named := List.mem_map_of_mem (f := NativeSharedLookupParent.Oracle.parameters) src
  rw [roles] at named
  simp only [List.mem_cons,List.not_mem_nil,or_false] at named
  have role : runtime.parameters = ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients := by
    rcases named with h | h | h | h | h | h | h <;> exact h
  have eqCtx : ConstructedGoldNativeOpening.context ctx.bundle .coefficients runtime = runtime := by
    change {runtime with parameters := _} = runtime
    rw [←role]
  change NativeGoldBatchAnySourceRisk.Accepted world (run ambient world).run.2 runtime ctx.batch native.workerFuel r.memory r.work at good
  rw [←eqCtx] at good
  let bundle := ctx.bundle
  let goal := (PrivateCoinByteAnyProfile.withProfile (ClassicalGoldRoleBundle.target bundle (ClassicalGoldRoleBundle.roleIndex .coefficients))
    r.before.profile).ctx
  have same : (ConstructedGoldNativeOpening.context bundle .coefficients runtime).parameters = goal.parameters := rfl
  have profile : runtime.parent.profile = goal.parent.profile := rfl
  let history := (run ambient world).run.2
  let responseFits := fits
  obtain ⟨prepared,different⟩ := wrong
  obtain ⟨before,parent,valid,fits⟩ := id good.1
  obtain ⟨digest,_,parsed,_,_⟩ := NativeGoldBatchPreparedChallenge.prepared_link (context bundle .coefficients runtime) world r.work
    prepared before parent valid fits responseFits
  have falseClaim := ConstructedGoldNativeOpening.public_wrong_implies_falseClaim bundle .coefficients runtime dummy world r.work
    prepared good.1 responseFits _ parsed history different
  let anchor := ConstructedGoldNativeOpening.target bundle .coefficients runtime
  have unique : 2*ConstructedGoldArithmeticCalibration.radius .coefficients <
      2^(NativeGoldBlockCode.logSize (context bundle .coefficients runtime).parameters.code) -
        (context bundle .coefficients runtime).parameters.code.messageBlocks.val+1 := by
    have height : NativeGoldBlockCode.logSize (context bundle .coefficients runtime).parameters.code =
        NativeBrakedownCalibration.height .goldilocks (ConstructedGoldArithmeticCalibration.role .coefficients) :=
      anchor.compatible.height
    have message : (context bundle .coefficients runtime).parameters.code.messageBlocks.val =
        NativeBrakedownCalibration.message .goldilocks (ConstructedGoldArithmeticCalibration.role .coefficients) :=
      anchor.compatible.message
    rw [height,message]
    decide +kernel
  let analysis : NativeGoldBatchLifetimeSoundness.Witness M dummy goal
      (ConstructedGoldArithmeticCalibration.radius .coefficients) world history :=
    { candidate := context bundle .coefficients runtime
      sameParameters := same
      sameProfile := profile
      primitive := (ConstructedGoldNativeOpening.origin bundle .coefficients runtime).primitiveAt _ rfl
      capacity := (ConstructedGoldNativeOpening.origin bundle .coefficients runtime).capacityAt _ rfl
      choose := ctx.batch
      verifierFuel := native.workerFuel
      memory := r.memory
      work := r.work
      decoded := _
      parsed := parsed
      responseFits := responseFits
      accepted := good
      falseClaim := falseClaim }
  exact ⟨ClosedByteMachineExecutableSoundness.ofAnalysis analysis anchor.tables anchor.message anchor.block anchor.blowup
    anchor.constructed unique⟩

end
end FormalProof4FHE.HasteBoots.NativeGoldAccumulatorReceiptCoverage
