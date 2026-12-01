module
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews
public import FormalProof4FHE.HasteBoots.OpeningLifetimeAnchorTransport
@[expose] public section

/-! Native lookup membership is priced jointly across all caller root
vectors and templates with one profile and retained Gold parameter bundle.
All actual failure branches are retained. Source-family inclusion and helper
reanchoring are pointwise; no union over contexts/proofs or repeated shared
hash charge is introduced. Work remains the specified byte-machine counter. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldNativeDynamicLookupMembershipWork
open ClassicalGoldRoleBundle (Bundle Stage)
open ConstructedGoldNativeLookupAllocation (helperTarget helperRole sourceRole)
open ConstructedGoldNativeLookupViews (View SourceIndex source sourceOrigin)
open ConstructedGoldNativeLookupChallengeWork (RebuiltCaller)
open InputIndexedOracle (Input World law)
open NativeRootMessage (Digest)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction)
open InterpreterScalarLifetime (privateProgram)
open MeasureTheory
noncomputable section

variable (Memory : Type) (bundle : Bundle) (stage : Stage) (profile : Digest)
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest)

/-- Every runtime horizon and actual original job may have its own complete
root vector, proof, requests, caller tables, parent input and analysis fuels.
The original shared profile is the only restriction on the caller template. -/
def Failure (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ view : View profile, ∃ caller : RebuiltCaller Memory bundle stage view.roots view.template
      (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ index : Fin caller.toCaller.origin.ready.jobs.length,
      CanonicalLookupMembership.Nonmember (caller.toCaller.data index) dummy

theorem include_fixed (view : View profile) (execution : Tape × World)
    (failed : ConstructedGoldNativeLookupMembershipWork.Failure Memory bundle stage view.roots view.template
      code publicData privateData dummy execution) :
    Failure Memory bundle stage profile code publicData privateData dummy execution := by
  obtain ⟨fuel,caller,index,bad⟩ := failed
  exact ⟨fuel,view,caller,index,bad⟩

/-- All dynamic native failures enter the same attained lookup/reference
events and one joint indexed PCS family. Reanchoring preserves the actual
helper candidate and all its accepted receipt/origin/claim data. -/
theorem covered (anchor : View profile) (call : NativeSharedLookupHelpers.Call NativeGoldPcsOpening.Opening)
    (execution : Tape × World) (failed : Failure Memory bundle stage profile code publicData privateData dummy execution) :
    (∃ fuel, PrivateCoinSeedOrderProbability.Bad code publicData privateData fuel execution) ∨
      (∃ fuel, PrivateCoinAllLookupChallengeProbability.Event code publicData privateData dummy fuel execution) ∨
      (∃ fuel, GlobalReferenceBad.Bad (privateProgram code publicData execution.1 privateData fuel) dummy execution.2) ∨
      PrivateCoinJointPcsLedger.Pcs Memory Memory code publicData privateData dummy
        (helperTarget bundle stage anchor.roots anchor.template call) (source bundle stage profile) (sourceOrigin bundle stage profile)
        (NativeBrakedownCalibration.radius .goldilocks (helperRole stage))
        (fun _ => NativeBrakedownCalibration.radius .goldilocks (sourceRole stage)) execution := by
  obtain ⟨fuel,view,caller,index,bad⟩ := failed
  rcases ConstructedGoldNativeLookupMembershipWork.covered Memory bundle stage view.roots view.template code publicData privateData dummy
      call execution ⟨fuel,caller,index,bad⟩ with seed | challenge | reference | pcs
  · exact Or.inl seed
  · exact Or.inr (Or.inl challenge)
  · exact Or.inr (Or.inr (Or.inl reference))
  · right; right; right
    have sameProfile := (ConstructedGoldNativeLookupViews.helper_profile bundle stage view call).trans
      (ConstructedGoldNativeLookupViews.helper_profile bundle stage anchor call).symm
    have anchored := OpeningLifetimeAnchorTransport.pcs Memory Memory code publicData privateData dummy
      (helperTarget bundle stage view.roots view.template call) (helperTarget bundle stage anchor.roots anchor.template call)
      (ConstructedGoldNativeLookupViews.helper_parameters bundle stage view anchor call call) sameProfile _ _ _ _ execution pcs
    exact LookupPcsFamilyInclusion.include_family Memory Memory code publicData privateData dummy
      (helperTarget bundle stage anchor.roots anchor.template call) (source bundle stage profile) (sourceOrigin bundle stage profile)
      (NativeBrakedownCalibration.radius .goldilocks (helperRole stage))
      (fun _ => NativeBrakedownCalibration.radius .goldilocks (sourceRole stage)) (fun slot => ⟨view,slot⟩) execution anchored

/-- One shared ledger prices all dynamic root/template choices. Every
family origin and calibration is derived from the retained objects. The
anchor is an actual original helper receipt of an actual failing caller. -/
theorem bound (coins : Measure Tape) :
    (coins.prod law) {execution | Failure Memory bundle stage profile code publicData privateData dummy execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * LookupMembershipWork.rate := by
  classical
  by_cases present : ∃ execution, Failure Memory bundle stage profile code publicData privateData dummy execution
  · obtain ⟨execution,_,view,caller,index,_⟩ := present
    obtain ⟨receipt,_,_⟩ := caller.toCaller.helper_receipt index
    let target := helperTarget bundle stage view.roots view.template receipt.call
    have admitted := ConstructedGoldNativeLookupViews.helper_admitted bundle stage view receipt.call
    have width : 3 ≤ target.parameters.width.val := by
      rw [admitted.width]
      cases helperRole stage <;> decide +kernel
    have included : {execution | Failure Memory bundle stage profile code publicData privateData dummy execution} ⊆
        {execution | ∃ fuel, PrivateCoinSeedOrderProbability.Bad code publicData privateData fuel execution} ∪
        {execution | (∃ fuel, PrivateCoinAllLookupChallengeProbability.Event code publicData privateData dummy fuel execution) ∨
          (∃ fuel, GlobalReferenceBad.Bad (privateProgram code publicData execution.1 privateData fuel) dummy execution.2) ∨
          PrivateCoinJointPcsLedger.Pcs Memory Memory code publicData privateData dummy target (source bundle stage profile)
            (sourceOrigin bundle stage profile) (NativeBrakedownCalibration.radius .goldilocks (helperRole stage))
            (fun _ => NativeBrakedownCalibration.radius .goldilocks (sourceRole stage)) execution} := by
      intro execution failed
      exact covered Memory bundle stage profile code publicData privateData dummy view receipt.call execution failed
    apply (measure_mono included).trans ((measure_union_le _ _).trans ?_)
    apply (add_le_add (PrivateCoinSeedOrderProbability.lifetime_le_159 coins code publicData privateData)
      (CanonicalAllLookupJointWorkBound.bound Memory Memory code publicData privateData dummy profile target
        (ConstructedGoldNativeLookupViews.helperOrigin bundle stage view receipt.call) (helperRole stage) admitted width
        (source bundle stage profile) (sourceOrigin bundle stage profile) (fun _ => sourceRole stage)
        (ConstructedGoldNativeLookupViews.source_admitted bundle stage profile)
        (ConstructedGoldNativeLookupViews.source_profiles bundle stage profile) coins)).trans
    exact le_of_eq (by rw [LookupMembershipWork.rate,mul_add,add_comm])
  · have empty : {execution | Failure Memory bundle stage profile code publicData privateData dummy execution} = ∅ := by
      ext execution
      simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
      exact fun failed => present ⟨execution,failed⟩
    rw [empty,measure_empty]
    exact zero_le

/-- The 128-bit specified-work membership bound holds jointly across all
dynamic native caller contexts, runtime horizons and original job ordinals
with this profile and retained Gold parameter bundle/stage. -/
theorem work_128 (coins : Measure Tape) :
    (2 : ENNReal)^128 * (coins.prod law) {execution | Failure Memory bundle stage profile code publicData privateData dummy execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData := by
  calc
    _ ≤ (2 : ENNReal)^128 * (PrivateCoinByteWork.expectedWork coins code publicData privateData * LookupMembershipWork.rate) :=
      mul_le_mul' le_rfl (bound Memory bundle stage profile code publicData privateData dummy coins)
    _ ≤ (2 : ENNReal)^128 * (PrivateCoinByteWork.expectedWork coins code publicData privateData * (1/(2 : ENNReal)^128)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl LookupMembershipWork.rate_le_128)
    _ = PrivateCoinByteWork.expectedWork coins code publicData privateData * ((2 : ENNReal)^128*(1/(2 : ENNReal)^128)) := by ac_rfl
    _ = _ := by rw [one_div,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),mul_one]

end
end FormalProof4FHE.HasteBoots.ConstructedGoldNativeDynamicLookupMembershipWork
