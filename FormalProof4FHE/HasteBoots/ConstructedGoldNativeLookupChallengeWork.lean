module
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges
public import FormalProof4FHE.HasteBoots.LookupMembershipWork
@[expose] public section

/-! Compression and reciprocal misses of actual constructed Gold callers
are priced over all runtime horizons and original job ordinals. Original
request rebuilding supplies public guards, retained objects supply every
calibration, and an actual failing helper receipt anchors the shared ledger.
The work counter remains the specified byte interpreter's counter. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallengeWork
open ClassicalGoldRoleBundle (Bundle Stage)
open ConstructedGoldNativeIdentityWork (Caller)
open ConstructedGoldNativeLookupChallenges (CompressionMiss ReciprocalMiss)
open ConstructedGoldNativeLookupAllocation (allocation helperTarget helperRole sourceRole)
open NativePrefixCodec (Vector)
open NativeRootMessage (Digest)
open NativeGoldBatchOpening (Opening)
open InputIndexedOracle (Input World law)
open OracleProgram (Program)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction)
open InterpreterScalarLifetime (privateProgram)
open MeasureTheory
noncomputable section

variable (Memory : Type) (bundle : Bundle) (stage : Stage) (roots : Vector Digest)
    (template : NativeGoldHelperVerification.Context (Vector Opening))

local notation "Ctx" => ConstructedGoldNativeLookupContext.context bundle stage roots template
local notation "Alloc" => allocation bundle stage roots template

/-- Native request rebuilding is the only added provenance; there is no
stored public-geometry guard, chosen challenge, first read or kernel event. -/
structure RebuiltCaller {A : Type} (program : Program A) (world : World)
    extends Caller Memory bundle stage roots template program world where
  policy : NativeSharedLookupValues.Policy
  requests : Vector NativeLookupRequestWire.Request
  rebuilt : LookupRequestRebuild.rebuild policy requests = some (Ctx).requests

variable (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest)

def Failure (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ caller : RebuiltCaller Memory bundle stage roots template
      (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ index : Fin caller.toCaller.origin.ready.jobs.length,
      CompressionMiss caller.toCaller index dummy ∨ ReciprocalMiss caller.toCaller index dummy

/-- Both native misses reach their actual attained challenge events; the
original seed-order exception is retained for the joint work ledger. -/
theorem covered (execution : Tape × World)
    (failed : Failure Memory bundle stage roots template code publicData privateData dummy execution) :
    (∃ fuel, PrivateCoinSeedOrderProbability.Bad code publicData privateData fuel execution) ∨
      ∃ fuel, PrivateCoinAllLookupChallengeProbability.Event code publicData privateData dummy fuel execution := by
  obtain ⟨fuel,caller,index,compression | reciprocal⟩ := failed
  · rcases ConstructedGoldNativeLookupChallenges.compression_covered caller.toCaller caller.policy caller.requests caller.rebuilt
        index dummy compression with seed | attained
    · exact Or.inl ⟨fuel,seed⟩
    · exact Or.inr ⟨fuel,Or.inr attained⟩
  · rcases ConstructedGoldNativeLookupChallenges.reciprocal_covered caller.toCaller caller.policy caller.requests caller.rebuilt
        index dummy reciprocal with seed | attained
    · exact Or.inl ⟨fuel,seed⟩
    · exact Or.inr ⟨fuel,Or.inl (Or.inr attained)⟩

/-- Joint scalar/PCS/hash/reference pricing also covers these two native
challenge branches, keeping shared bad events charged once. All target and
calibration admissions follow from retained objects and an actual receipt. -/
theorem bound (coins : Measure Tape) :
    (coins.prod law) {execution | Failure Memory bundle stage roots template code publicData privateData dummy execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * LookupMembershipWork.rate := by
  classical
  by_cases present : ∃ execution, Failure Memory bundle stage roots template code publicData privateData dummy execution
  · obtain ⟨execution,_,caller,index,_⟩ := present
    obtain ⟨receipt,_,_⟩ := caller.toCaller.helper_receipt index
    let target := helperTarget bundle stage roots template receipt.call
    let helperOrigin := AllocatedOpeningLifetimeBound.helperOrigin Ctx (Alloc).entries (Alloc).reachable (Alloc).helperHandle
      (Alloc).references (Alloc).template (Alloc).assembled target rfl
    let sourceOrigin := RegistryPublicSource.origin Ctx (Alloc).entries (Alloc).reachable (Alloc).references
      (AllocatedLookupContext.assemble_spec (Alloc).entries (Alloc).helperHandle (Alloc).references (Alloc).template Ctx (Alloc).assembled).1
    have admitted := ConstructedGoldNativeLookupAllocation.helper_admitted bundle stage roots template receipt.call
    have width : 3 ≤ target.parameters.width.val := by
      rw [admitted.width]
      cases helperRole stage <;> decide +kernel
    have included : {execution | Failure Memory bundle stage roots template code publicData privateData dummy execution} ⊆
        {execution | ∃ fuel, PrivateCoinSeedOrderProbability.Bad code publicData privateData fuel execution} ∪
        {execution | (∃ fuel, PrivateCoinAllLookupChallengeProbability.Event code publicData privateData dummy fuel execution) ∨
          (∃ fuel, GlobalReferenceBad.Bad (privateProgram code publicData execution.1 privateData fuel) dummy execution.2) ∨
          PrivateCoinJointPcsLedger.Pcs Memory Memory code publicData privateData dummy target (RegistryPublicSource.context Ctx)
            sourceOrigin (NativeBrakedownCalibration.radius .goldilocks (helperRole stage))
            (fun _ => NativeBrakedownCalibration.radius .goldilocks (sourceRole stage)) execution} := by
      intro execution failed
      rcases covered Memory bundle stage roots template code publicData privateData dummy execution failed with seed | challenge
      · exact Or.inl seed
      · exact Or.inr (Or.inl challenge)
    apply (measure_mono included).trans ((measure_union_le _ _).trans ?_)
    apply (add_le_add (PrivateCoinSeedOrderProbability.lifetime_le_159 coins code publicData privateData)
      (CanonicalAllLookupJointWorkBound.bound Memory Memory code publicData privateData dummy (Ctx).parent.profile target helperOrigin
        (helperRole stage) admitted width (RegistryPublicSource.context Ctx) sourceOrigin (fun _ => sourceRole stage)
        (ConstructedGoldNativeLookupAllocation.source_admitted bundle stage roots template)
        (IndexedSourceFieldReduction.registry_profiles Ctx) coins)).trans
    exact le_of_eq (by rw [LookupMembershipWork.rate,mul_add,add_comm])
  · have empty : {execution | Failure Memory bundle stage roots template code publicData privateData dummy execution} = ∅ := by
      ext execution
      simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
      exact fun failed => present ⟨execution,failed⟩
    rw [empty,measure_empty]
    exact zero_le

/-- All original compression and reciprocal misses of completed constructed
callers satisfy the 128-bit specified-work bound, without a horizon, job
count, query/retry cutoff or supplied analysis certificate. -/
theorem work_128 (coins : Measure Tape) :
    (2 : ENNReal)^128 * (coins.prod law) {execution | Failure Memory bundle stage roots template code publicData privateData dummy execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData := by
  calc
    _ ≤ (2 : ENNReal)^128 * (PrivateCoinByteWork.expectedWork coins code publicData privateData * LookupMembershipWork.rate) :=
      mul_le_mul' le_rfl (bound Memory bundle stage roots template code publicData privateData dummy coins)
    _ ≤ (2 : ENNReal)^128 * (PrivateCoinByteWork.expectedWork coins code publicData privateData * (1/(2 : ENNReal)^128)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl LookupMembershipWork.rate_le_128)
    _ = PrivateCoinByteWork.expectedWork coins code publicData privateData * ((2 : ENNReal)^128*(1/(2 : ENNReal)^128)) := by ac_rfl
    _ = _ := by rw [one_div,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),mul_one]

end
end FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallengeWork
