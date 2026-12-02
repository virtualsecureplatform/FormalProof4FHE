module
public import FormalProof4FHE.HasteBoots.SingleOpeningProfileErasure
@[expose] public section

/-! The single-opening joint work bound of `OriginalHelperJointProbability`
for every transcript profile identifier at once. The profile of an accepted
call may be computed from the same oracle history; the exposure events do not
depend on it (`SingleOpeningProfileErasure`), so one hazard budget is charged.
Parameters, constructor provenance and calibration stay fixed. The shared
hash event is excluded, not bounded, here. -/
namespace FormalProof4FHE.HasteBoots.OriginalHelperAnyProfile
open MeasureTheory
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction)
open PrivateCoinByteRequest (command)
open NativeGoldPcsExecution (Context)
open NativeRootMessage (Digest)
open OriginalHelperJointProbability (rate ActualFailure)
noncomputable section
local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

/-- Replace only the profile identifier of the context's transcript. -/
def retarget (ctx : Context) (profile : Digest) : Context :=
  { ctx with transcript := { ctx.transcript with profile := profile } }

def origin {ctx : Context} (original : CacheBackedSingleOpening.Origin ctx) (profile : Digest) :
    CacheBackedSingleOpening.Origin (retarget ctx profile) :=
  ⟨original.request,original.config,original.reachable,original.result,original.finished,original.retained⟩

/-- An accepted false single opening with the fixed parameters and any profile. -/
def Failure (Memory : Type) (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input)
    (dummy : Digest) (ctx : Context) (radius : ℕ) (execution : Tape × World) : Prop :=
  ∃ profile : Digest, ActualFailure Memory code publicData privateData dummy (retarget ctx profile) radius execution

theorem failure_measurable (Memory : Type) (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input)
    (dummy : Digest) (ctx : Context) (radius : ℕ) :
    MeasurableSet {execution | Failure Memory code publicData privateData dummy ctx radius execution} := by
  have union : {execution | Failure Memory code publicData privateData dummy ctx radius execution} =
      ⋃ profile : Digest, {execution | ActualFailure Memory code publicData privateData dummy (retarget ctx profile) radius execution} := by
    ext execution
    simp only [Failure,Set.mem_ofPred_eq,Set.mem_iUnion]
  rw [union]
  exact MeasurableSet.iUnion fun profile =>
    OriginalHelperJointProbability.actual_measurable Memory code publicData privateData dummy (retarget ctx profile) radius

theorem section_bound (Memory : Type) (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input)
    (tape : Tape) (dummy : Digest) (ctx : Context) (original : CacheBackedSingleOpening.Origin ctx)
    (role : NativeBrakedownCalibration.Role) (compatible : SingleOpeningCalibration.Matches ctx role) (width : 3 ≤ ctx.parameters.width.val) :
    law {world | Failure Memory code publicData privateData dummy ctx (NativeBrakedownCalibration.radius .goldilocks role) (tape,world) ∧
      ¬∃ index, PrivateCoinSharedHash.Root code publicData privateData dummy index (tape,world)} ≤
      PrivateCoinByteFixed.expectedWork code publicData tape privateData * rate := by
  have included : {world | Failure Memory code publicData privateData dummy ctx (NativeBrakedownCalibration.radius .goldilocks role) (tape,world) ∧
      ¬∃ index, PrivateCoinSharedHash.Root code publicData privateData dummy index (tape,world)} ⊆
      {world | ∃ index, PrivateCoinHelperGoldRisk.event code publicData tape dummy ctx original.primitive role ctx.transcript.profile
        (PrivateCoinByteFixed.history code publicData tape privateData index world).run world ∨
        SingleOpeningEarlyReceiptBound.event ctx.transcript.profile (command code publicData tape)
          (PrivateCoinByteFixed.history code publicData tape privateData index world).run world} := by
    rintro world ⟨⟨profile,index,⟨witness⟩⟩,safe⟩
    rcases OriginalHelperInstructionCoverage.witness_covered Memory code publicData privateData tape index world dummy
        (retarget ctx profile) (origin original profile) _ width safe witness with
      ⟨earlier,early⟩ | ⟨earlier,field⟩ | ⟨earlier,column⟩
    · exact ⟨earlier,Or.inr ((SingleOpeningProfileErasure.receipt_event profile ctx.transcript.profile _ _ world).mp early)⟩
    · have moved := (SingleOpeningEventContext.field_event dummy (retarget ctx profile) ctx rfl (origin original profile).primitive
        original.primitive _ profile _ _ world).mp field
      exact ⟨earlier,Or.inl (Or.inl ((SingleOpeningProfileErasure.field_event dummy ctx original.primitive _ profile
        ctx.transcript.profile _ _ world).mp moved))⟩
    · have moved := (SingleOpeningEventContext.profile_column_event dummy (retarget ctx profile) ctx rfl (origin original profile).primitive
        original.primitive _ profile _ _ world).mp column
      exact ⟨earlier,Or.inl (Or.inr ((SingleOpeningProfileErasure.profile_column_event dummy ctx original.primitive profile
        ctx.transcript.profile _ _ _ world).mp moved))⟩
  have bounded := (measure_mono included).trans (PrivateCoinHelperGoldRisk.exposure_lifetime_le_work code publicData tape dummy ctx
    original.primitive role original compatible ctx.transcript.profile privateData)
  simpa only [rate,mul_comm] using bounded

/-- One calibrated hazard budget covers every profile identifier. -/
theorem joint_bound (Memory : Type) (coins : Measure Tape) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (ctx : Context) (original : CacheBackedSingleOpening.Origin ctx)
    (role : NativeBrakedownCalibration.Role) (compatible : SingleOpeningCalibration.Matches ctx role) (width : 3 ≤ ctx.parameters.width.val) :
    (coins.prod law) {execution | Failure Memory code publicData privateData dummy ctx (NativeBrakedownCalibration.radius .goldilocks role) execution ∧
      ¬∃ index, PrivateCoinSharedHash.Root code publicData privateData dummy index execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * rate := by
  have measurable := (failure_measurable Memory code publicData privateData dummy ctx (NativeBrakedownCalibration.radius .goldilocks role)).inter
    (OriginalHelperJointProbability.root_measurable code publicData privateData dummy).compl
  apply (PrivateCoinLifetime.independent_work_bound coins _ measurable
    (fun execution => PrivateCoinByteWork.lifetimeWork code publicData privateData execution * rate)
    ((PrivateCoinByteWork.lifetimeWork_measurable code publicData privateData).mul_const rate).aemeasurable ?_).trans
  · exact le_of_eq (lintegral_mul_const rate (PrivateCoinByteWork.lifetimeWork_measurable code publicData privateData))
  · intro tape
    change _ ≤ ∫⁻ world, PrivateCoinByteFixed.lifetimeWork code publicData tape privateData world * rate ∂law
    rw [lintegral_mul_const rate (PrivateCoinByteFixed.lifetimeWork_measurable code publicData tape privateData)]
    exact section_bound Memory code publicData privateData tape dummy ctx original role compatible width

end
end FormalProof4FHE.HasteBoots.OriginalHelperAnyProfile
