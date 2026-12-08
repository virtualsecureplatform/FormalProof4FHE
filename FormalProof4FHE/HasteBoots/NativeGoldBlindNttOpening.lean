module
public import FormalProof4FHE.HasteBoots.NativeGoldBlindNttExposure
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeGoldBlindNttOpening
open ConstructedGoldNativeOpening (context)
open OracleProgram (run)
noncomputable section

/-- An incorrect opening on either side of an observed main-role NTT link
gives the main-role batch failure at the receipt's actual profile. -/
theorem witness {M A : Type} (native : NativeGoldNttRelationProgram.Context)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (work : NativeGoldNttRelationSampling.Prepared) (progress : NativeGoldNttRelationOpenings.Progress M)
    (ambient : OracleProgram.Program A) (bundle : ClassicalGoldRoleBundle.Bundle) (dummy : NativeRootMessage.Digest)
    (computed : (run (NativeGoldNttRelationProgram.program native choose memory) world).run.1 = .verification work (.done progress))
    (observed : (run (NativeGoldNttRelationProgram.program native choose memory) world).run.2.Sublist (run ambient world).run.2)
    (framed : NativeTranscriptFraming.Framed native.parent) (n : native.shape.polynomialSize.val = 1024)
    (width : native.shape.width.val = 4)
    (coRole : native.coefficients.parameters = ClassicalGoldRoleBundle.parameters bundle .coefficients)
    (evRole : native.evaluations.parameters = ClassicalGoldRoleBundle.parameters bundle .coefficients)
    (error : NativeGoldBlindNttMiss.OpeningError native progress bundle dummy world (run ambient world).run.2) :
    ∃ profile, Nonempty (ClosedByteMachineExecutableSoundness.Witness M dummy
      (PrivateCoinByteAnyProfile.withProfile (ClassicalGoldRoleBundle.target bundle (ClassicalGoldRoleBundle.roleIndex .coefficients)) profile).ctx
      (ConstructedGoldArithmeticCalibration.radius .coefficients) world (run ambient world).run.2) := by
  obtain ⟨r,member,wrong⟩ := error
  refine ⟨r.before.profile,?_⟩
  let runtime := r.call.context native.tables native.fieldFuel r.before
  have facts := NativeGoldNttRelationProgram.initialized native choose memory world work progress computed
  have hit := List.mem_map_of_mem (f := NativeGoldNttRelationOpenings.Receipt.call) member
  rw [facts.calls] at hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  have role : runtime.parameters = ClassicalGoldRoleBundle.parameters bundle .coefficients := by
    change r.call.source.parameters = _
    rcases hit with left | right
    · rw [left]; exact coRole
    · rw [right]; exact evRole
  have bounds : (ClassicalGoldRoleBundle.parameters bundle .coefficients).width.val ≤ 4 ∧
      (ClassicalGoldRoleBundle.parameters bundle .coefficients).numVariables.val ≤ 21 :=
    ⟨ClassicalGoldParameterBounds.stage_width bundle .coefficients,ClassicalGoldParameterBounds.stage_arity bundle .coefficients⟩
  obtain ⟨frames,fits⟩ := ConstructedGoldPbsNttLinks.receipt_framed native choose memory world work progress computed width.le n.le
    (by rw [coRole]; exact bounds) (by rw [evRole]; exact bounds) framed r member
  have checked := facts.receipts r member
  have good : NativeGoldBatchAnySourceRisk.Accepted world (run ambient world).run.2 runtime choose native.workerFuel r.memory r.work :=
    ⟨frames,r.completion,r.after,checked.1,checked.2,(facts.observed r member).trans observed⟩
  have eqCtx : ConstructedGoldNativeOpening.context bundle .coefficients runtime = runtime := by
    change {runtime with parameters := _} = runtime
    rw [←role]
  change NativeGoldBatchAnySourceRisk.Accepted world (run ambient world).run.2 runtime choose native.workerFuel r.memory r.work at good
  rw [←eqCtx] at good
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
      choose := choose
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
end FormalProof4FHE.HasteBoots.NativeGoldBlindNttOpening
