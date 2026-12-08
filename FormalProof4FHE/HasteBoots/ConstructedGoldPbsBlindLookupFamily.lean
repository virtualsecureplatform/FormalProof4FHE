module
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupMembershipWork
public import FormalProof4FHE.HasteBoots.OriginalHelperAnyProfile
public import FormalProof4FHE.HasteBoots.PrivateCoinByteAnyProfile
public import FormalProof4FHE.HasteBoots.PrivateCoinOpeningWitness
public import FormalProof4FHE.HasteBoots.OpeningLifetimeAnchorTransport
@[expose] public section

/-! Lifetime cover of the lookup jobs of both blind-rotation radix calls. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindLookupFamily
open ClassicalGoldRoleBundle (Bundle Stage roleIndex parameters)
open ConstructedGoldNativeLookupContext (helperStage)
open ConstructedGoldNativeLookupAllocation (helperTarget helperRole sourceRole)
open NativePrefixCodec (Vector)
open NativeRootMessage (Digest)
open NativeGoldBatchOpening (Opening)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction)
open InterpreterScalarLifetime (privateProgram)
open MeasureTheory
noncomputable section

/-- Native lookup nonmembership of the blind-rotation coefficient stage for some
registry roots and caller template. -/
def Failure (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World) : Prop :=
  ∃ (roots : Vector Digest) (template : NativeGoldHelperVerification.Context (Vector Opening)),
    ConstructedGoldNativeLookupMembershipWork.Failure Memory bundle .coefficients roots template
      code publicData privateData dummy execution

theorem helperStage_main : helperStage .coefficients = .helper := rfl

/-- Parameter-only representative of the helper single opening of the
blind-rotation coefficient lookup. Only its parameters enter the hazard events. -/
def helperAnchor (bundle : Bundle) : NativeGoldPcsExecution.Context where
  tables := ⟨fun _ => false, fun _ => false, fun _ => none⟩
  parameters := parameters bundle (helperStage .coefficients)
  transcript := ⟨[], fun _ => 0⟩
  root := fun _ => 0
  query := ⟨[], by decide⟩
  claimed := ⟨[], by decide⟩
  opening := ⟨⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩
  fieldFuel := 0

def helperAnchorOrigin (bundle : Bundle) : CacheBackedSingleOpening.Origin (helperAnchor bundle) :=
  AllocatedSingleOpeningOrigin.ofEntry (ClassicalGoldRoleBundle.entry bundle (roleIndex (helperStage .coefficients)))
    (ClassicalGoldRoleBundle.entry_good bundle (roleIndex (helperStage .coefficients))) (helperAnchor bundle) rfl

theorem helperAnchor_matches (bundle : Bundle) :
    SingleOpeningCalibration.Matches (helperAnchor bundle) (helperRole .coefficients) :=
  ⟨(ClassicalGoldRoleBundle.target bundle (roleIndex (helperStage .coefficients))).compatible.width,
    (ClassicalGoldRoleBundle.target bundle (roleIndex (helperStage .coefficients))).compatible.height,
    (ClassicalGoldRoleBundle.target bundle (roleIndex (helperStage .coefficients))).compatible.message,
    (ClassicalGoldRoleBundle.target bundle (roleIndex (helperStage .coefficients))).compatible.queries⟩

theorem helperAnchor_width (bundle : Bundle) : 3 ≤ (helperAnchor bundle).parameters.width.val := by
  rw [(helperAnchor_matches bundle).width]
  decide +kernel

variable (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest)

/-- A lifetime failure of any native helper call of the stage is a failure of
the fixed anchor at that call's profile. -/
theorem helper_any (roots : Vector Digest) (template : NativeGoldHelperVerification.Context (Vector Opening))
    (call : NativeSharedLookupHelpers.Call NativeGoldPcsOpening.Opening) (execution : Tape × World) (fuel : ℕ)
    (failed : SingleOpeningLifetimeSoundness.Failure Memory dummy (helperTarget bundle .coefficients roots template call)
      (NativeBrakedownCalibration.radius .goldilocks (helperRole .coefficients))
      (SingleOpeningLifetimeSoundness.clean (privateProgram code publicData execution.1 privateData fuel)) id
      OracleProgramMachine.step execution.2) :
    OriginalHelperAnyProfile.Failure Memory code publicData privateData dummy (helperAnchor bundle)
      (NativeBrakedownCalibration.radius .goldilocks (helperRole .coefficients)) execution := by
  obtain ⟨index,_,⟨witness⟩⟩ := PrivateCoinOpeningWitness.helper Memory code publicData privateData execution.1 fuel
    execution.2 dummy _ _ failed
  exact ⟨(helperTarget bundle .coefficients roots template call).transcript.profile,index,
    ⟨OpeningLifetimeAnchorTransport.witness (left := helperTarget bundle .coefficients roots template call)
      (right := OriginalHelperAnyProfile.retarget (helperAnchor bundle)
        (helperTarget bundle .coefficients roots template call).transcript.profile) rfl rfl witness⟩⟩

/-- A lifetime failure of any registry source of the stage is a failure of the
registered blind-rotation coefficient batch target at that source's profile. -/
theorem source_any (roots : Vector Digest) (template : NativeGoldHelperVerification.Context (Vector Opening))
    (slot : Fin (ConstructedGoldNativeLookupContext.context bundle .coefficients roots template).registry.val.length)
    (origin : CacheBackedCodeOrigin.Origin
      (RegistryPublicSource.context (ConstructedGoldNativeLookupContext.context bundle .coefficients roots template) slot))
    (execution : Tape × World) (fuel : ℕ)
    (failed : CacheBackedBatchLifetimeSoundness.Failure Memory dummy
      (RegistryPublicSource.context (ConstructedGoldNativeLookupContext.context bundle .coefficients roots template) slot) origin
      (NativeBrakedownCalibration.radius .goldilocks (sourceRole .coefficients))
      (SingleOpeningLifetimeSoundness.clean (privateProgram code publicData execution.1 privateData fuel)) id
      OracleProgramMachine.step execution.2) :
    PrivateCoinByteAnyProfile.Failure Memory code publicData privateData dummy
      (ClassicalGoldRoleBundle.target bundle (roleIndex .coefficients)) execution := by
  have native := (CacheBackedBatchLifetimeSoundness.failure_iff Memory dummy _ origin _ _ id _ execution.2).mp failed
  obtain ⟨index,_,⟨witness⟩⟩ := PrivateCoinOpeningWitness.source Memory code publicData privateData execution.1 fuel
    execution.2 dummy _ _ native
  let target := ClassicalGoldRoleBundle.target bundle (roleIndex .coefficients)
  have same : witness.candidate.parameters = target.ctx.parameters :=
    witness.sameParameters.trans (ConstructedGoldNativeLookupContext.registry_parameters bundle .coefficients roots slot)
  let moved : NativeGoldBatchLifetimeSoundness.Witness Memory dummy
      (PrivateCoinByteAnyProfile.withProfile target witness.candidate.parent.profile).ctx
      (NativeBrakedownCalibration.radius .goldilocks (sourceRole .coefficients)) execution.2
      (PrivateCoinByteLineage.history code publicData privateData execution.1 index execution.2).run.2 :=
    {witness with sameParameters := same, sameProfile := rfl}
  have constructed : NativeGoldBlockCode.build target.tables target.message target.block target.blowup =
      .ok witness.candidate.parameters.code := by
    rw [same]
    exact target.constructed
  have unique : 2*NativeBrakedownCalibration.radius .goldilocks (sourceRole .coefficients) <
      2^(NativeGoldBlockCode.logSize witness.candidate.parameters.code)-witness.candidate.parameters.code.messageBlocks.val+1 := by
    rw [same,target.compatible.height,target.compatible.message]
    change 2*NativeBrakedownCalibration.radius .goldilocks (sourceRole .coefficients) <
      2^(NativeBrakedownCalibration.height .goldilocks (sourceRole .coefficients))-
        NativeBrakedownCalibration.message .goldilocks (sourceRole .coefficients)+1
    decide +kernel
  exact ⟨witness.candidate.parent.profile,index,
    ⟨ClosedByteMachineExecutableSoundness.ofAnalysis moved target.tables target.message target.block target.blowup constructed unique⟩⟩

/-- Pointwise cover of the any-context lookup failure. The first two cases
are the events already charged by the machine hash and reference ledgers. -/
theorem covered (execution : Tape × World)
    (failed : Failure Memory bundle code publicData privateData dummy execution) :
    (∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution) ∨
      (∃ fuel, GlobalReferenceBad.OtherBad (privateProgram code publicData execution.1 privateData fuel) execution.2) ∨
      (∃ fuel, PrivateCoinSeedOrderProbability.Bad code publicData privateData fuel execution) ∨
      (∃ fuel, PrivateCoinAllLookupChallengeProbability.Event code publicData privateData dummy fuel execution) ∨
      OriginalHelperAnyProfile.Failure Memory code publicData privateData dummy (helperAnchor bundle)
        (NativeBrakedownCalibration.radius .goldilocks (helperRole .coefficients)) execution ∨
      PrivateCoinByteAnyProfile.Failure Memory code publicData privateData dummy
        (ClassicalGoldRoleBundle.target bundle (roleIndex .coefficients)) execution := by
  obtain ⟨roots,template,original⟩ := failed
  obtain ⟨_,caller,index,_⟩ := id original
  obtain ⟨receipt,_,_⟩ := caller.toCaller.helper_receipt index
  rcases ConstructedGoldNativeLookupMembershipWork.covered Memory bundle .coefficients roots template code publicData
      privateData dummy receipt.call execution original with seed | challenge | ⟨fuel,root | other⟩ | ⟨fuel,bad | helper | ⟨slot,batch⟩⟩
  · exact Or.inr (Or.inr (Or.inl seed))
  · exact Or.inr (Or.inr (Or.inr (Or.inl challenge)))
  · exact Or.inl ⟨fuel,root⟩
  · exact Or.inr (Or.inl ⟨fuel,other⟩)
  · exact Or.inl ⟨fuel,(PrivateCoinSharedHash.source_bad_iff _ dummy execution.2).mp bad⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (helper_any Memory bundle code publicData privateData dummy roots template receipt.call execution fuel helper)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (source_any Memory bundle code publicData privateData dummy roots template slot _ execution fuel batch)))))

/-- Outside the machine hash event, the helper case for every profile is
charged once to expected specified work. -/
theorem helper_bound (coins : Measure Tape) :
    (coins.prod law) {execution | OriginalHelperAnyProfile.Failure Memory code publicData privateData dummy (helperAnchor bundle)
        (NativeBrakedownCalibration.radius .goldilocks (helperRole .coefficients)) execution ∧
      ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * OriginalHelperJointProbability.rate :=
  OriginalHelperAnyProfile.joint_bound Memory coins code publicData privateData dummy (helperAnchor bundle)
    (helperAnchorOrigin bundle) (helperRole .coefficients) (helperAnchor_matches bundle) (helperAnchor_width bundle)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindLookupFamily
