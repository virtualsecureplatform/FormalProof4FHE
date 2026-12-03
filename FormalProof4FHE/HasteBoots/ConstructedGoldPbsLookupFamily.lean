module
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupMembershipWork
public import FormalProof4FHE.HasteBoots.OriginalHelperAnyProfile
public import FormalProof4FHE.HasteBoots.PrivateCoinByteAnyProfile
public import FormalProof4FHE.HasteBoots.PrivateCoinOpeningWitness
public import FormalProof4FHE.HasteBoots.OpeningLifetimeAnchorTransport
@[expose] public section

/-! Native lookup nonmembership of the final-coefficient stage for every
registry root vector, caller template and transcript profile at once.

`Failure` is `ConstructedGoldNativeLookupMembershipWork.Failure` for some
roots and template. Claimed: the pointwise cover `covered` into the machine
hash event, the non-root reference events, the seed-order event, the lookup
challenge event, a single-opening failure of the fixed final-helper anchor
for some profile (`helper_any`), or a batch failure of the registered
final-coefficient target for some profile (`source_any`, the event that
`ConstructedGoldPbsNttOpenings.batchCase_failure` also maps into); the bound
`helper_bound` for the helper part outside the hash event at rate
`OriginalHelperJointProbability.rate`; the numeric bound `challenge_rate_le`.

Not claimed: any bound for `Failure` itself or for the other five cases; any
relation between `Failure` and an accepted verifier run. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsLookupFamily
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

/-- Native lookup nonmembership of the final-coefficient stage for some
registry roots and caller template. -/
def Failure (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World) : Prop :=
  ∃ (roots : Vector Digest) (template : NativeGoldHelperVerification.Context (Vector Opening)),
    ConstructedGoldNativeLookupMembershipWork.Failure Memory bundle .finalCoefficients roots template
      code publicData privateData dummy execution

theorem helperStage_final : helperStage .finalCoefficients = .finalHelper := rfl

/-- Parameter-only representative of the helper single opening of the
final-coefficient lookup. Only its parameters enter the hazard events. -/
def helperAnchor (bundle : Bundle) : NativeGoldPcsExecution.Context where
  tables := ⟨fun _ => false, fun _ => false, fun _ => none⟩
  parameters := parameters bundle (helperStage .finalCoefficients)
  transcript := ⟨[], fun _ => 0⟩
  root := fun _ => 0
  query := ⟨[], by decide⟩
  claimed := ⟨[], by decide⟩
  opening := ⟨⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩
  fieldFuel := 0

def helperAnchorOrigin (bundle : Bundle) : CacheBackedSingleOpening.Origin (helperAnchor bundle) :=
  AllocatedSingleOpeningOrigin.ofEntry (ClassicalGoldRoleBundle.entry bundle (roleIndex (helperStage .finalCoefficients)))
    (ClassicalGoldRoleBundle.entry_good bundle (roleIndex (helperStage .finalCoefficients))) (helperAnchor bundle) rfl

theorem helperAnchor_matches (bundle : Bundle) :
    SingleOpeningCalibration.Matches (helperAnchor bundle) (helperRole .finalCoefficients) :=
  ⟨(ClassicalGoldRoleBundle.target bundle (roleIndex (helperStage .finalCoefficients))).compatible.width,
    (ClassicalGoldRoleBundle.target bundle (roleIndex (helperStage .finalCoefficients))).compatible.height,
    (ClassicalGoldRoleBundle.target bundle (roleIndex (helperStage .finalCoefficients))).compatible.message,
    (ClassicalGoldRoleBundle.target bundle (roleIndex (helperStage .finalCoefficients))).compatible.queries⟩

theorem helperAnchor_width (bundle : Bundle) : 3 ≤ (helperAnchor bundle).parameters.width.val := by
  rw [(helperAnchor_matches bundle).width]
  decide +kernel

variable (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest)

/-- A lifetime failure of any native helper call of the stage is a failure of
the fixed anchor at that call's profile. -/
theorem helper_any (roots : Vector Digest) (template : NativeGoldHelperVerification.Context (Vector Opening))
    (call : NativeSharedLookupHelpers.Call NativeGoldPcsOpening.Opening) (execution : Tape × World) (fuel : ℕ)
    (failed : SingleOpeningLifetimeSoundness.Failure Memory dummy (helperTarget bundle .finalCoefficients roots template call)
      (NativeBrakedownCalibration.radius .goldilocks (helperRole .finalCoefficients))
      (SingleOpeningLifetimeSoundness.clean (privateProgram code publicData execution.1 privateData fuel)) id
      OracleProgramMachine.step execution.2) :
    OriginalHelperAnyProfile.Failure Memory code publicData privateData dummy (helperAnchor bundle)
      (NativeBrakedownCalibration.radius .goldilocks (helperRole .finalCoefficients)) execution := by
  obtain ⟨index,_,⟨witness⟩⟩ := PrivateCoinOpeningWitness.helper Memory code publicData privateData execution.1 fuel
    execution.2 dummy _ _ failed
  exact ⟨(helperTarget bundle .finalCoefficients roots template call).transcript.profile,index,
    ⟨OpeningLifetimeAnchorTransport.witness (left := helperTarget bundle .finalCoefficients roots template call)
      (right := OriginalHelperAnyProfile.retarget (helperAnchor bundle)
        (helperTarget bundle .finalCoefficients roots template call).transcript.profile) rfl rfl witness⟩⟩

/-- A lifetime failure of any registry source of the stage is a failure of the
registered final-coefficient batch target at that source's profile. -/
theorem source_any (roots : Vector Digest) (template : NativeGoldHelperVerification.Context (Vector Opening))
    (slot : Fin (ConstructedGoldNativeLookupContext.context bundle .finalCoefficients roots template).registry.val.length)
    (origin : CacheBackedCodeOrigin.Origin
      (RegistryPublicSource.context (ConstructedGoldNativeLookupContext.context bundle .finalCoefficients roots template) slot))
    (execution : Tape × World) (fuel : ℕ)
    (failed : CacheBackedBatchLifetimeSoundness.Failure Memory dummy
      (RegistryPublicSource.context (ConstructedGoldNativeLookupContext.context bundle .finalCoefficients roots template) slot) origin
      (NativeBrakedownCalibration.radius .goldilocks (sourceRole .finalCoefficients))
      (SingleOpeningLifetimeSoundness.clean (privateProgram code publicData execution.1 privateData fuel)) id
      OracleProgramMachine.step execution.2) :
    PrivateCoinByteAnyProfile.Failure Memory code publicData privateData dummy
      (ClassicalGoldRoleBundle.target bundle (roleIndex .finalCoefficients)) execution := by
  have native := (CacheBackedBatchLifetimeSoundness.failure_iff Memory dummy _ origin _ _ id _ execution.2).mp failed
  obtain ⟨index,_,⟨witness⟩⟩ := PrivateCoinOpeningWitness.source Memory code publicData privateData execution.1 fuel
    execution.2 dummy _ _ native
  let target := ClassicalGoldRoleBundle.target bundle (roleIndex .finalCoefficients)
  have same : witness.candidate.parameters = target.ctx.parameters :=
    witness.sameParameters.trans (ConstructedGoldNativeLookupContext.registry_parameters bundle .finalCoefficients roots slot)
  let moved : NativeGoldBatchLifetimeSoundness.Witness Memory dummy
      (PrivateCoinByteAnyProfile.withProfile target witness.candidate.parent.profile).ctx
      (NativeBrakedownCalibration.radius .goldilocks (sourceRole .finalCoefficients)) execution.2
      (PrivateCoinByteLineage.history code publicData privateData execution.1 index execution.2).run.2 :=
    {witness with sameParameters := same, sameProfile := rfl}
  have constructed : NativeGoldBlockCode.build target.tables target.message target.block target.blowup =
      .ok witness.candidate.parameters.code := by
    rw [same]
    exact target.constructed
  have unique : 2*NativeBrakedownCalibration.radius .goldilocks (sourceRole .finalCoefficients) <
      2^(NativeGoldBlockCode.logSize witness.candidate.parameters.code)-witness.candidate.parameters.code.messageBlocks.val+1 := by
    rw [same,target.compatible.height,target.compatible.message]
    change 2*NativeBrakedownCalibration.radius .goldilocks (sourceRole .finalCoefficients) <
      2^(NativeBrakedownCalibration.height .goldilocks (sourceRole .finalCoefficients))-
        NativeBrakedownCalibration.message .goldilocks (sourceRole .finalCoefficients)+1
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
        (NativeBrakedownCalibration.radius .goldilocks (helperRole .finalCoefficients)) execution ∨
      PrivateCoinByteAnyProfile.Failure Memory code publicData privateData dummy
        (ClassicalGoldRoleBundle.target bundle (roleIndex .finalCoefficients)) execution := by
  obtain ⟨roots,template,original⟩ := failed
  obtain ⟨_,caller,index,_⟩ := id original
  obtain ⟨receipt,_,_⟩ := caller.toCaller.helper_receipt index
  rcases ConstructedGoldNativeLookupMembershipWork.covered Memory bundle .finalCoefficients roots template code publicData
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
        (NativeBrakedownCalibration.radius .goldilocks (helperRole .finalCoefficients)) execution ∧
      ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * OriginalHelperJointProbability.rate :=
  OriginalHelperAnyProfile.joint_bound Memory coins code publicData privateData dummy (helperAnchor bundle)
    (helperAnchorOrigin bundle) (helperRole .finalCoefficients) (helperAnchor_matches bundle) (helperAnchor_width bundle)

/-- The lookup challenge rate `71/q^3 + 2/2^132` is at most `1/2^131 + 1/2^184`. -/
theorem challenge_rate_le : PrivateCoinAllLookupChallengeProbability.rate ≤ 1/(2 : ENNReal)^131 + 1/(2 : ENNReal)^184 := by
  have finite : PrivateCoinAllLookupChallengeProbability.finiteRate ≤ 1/(2 : NNReal)^131 + 1/(2 : NNReal)^184 := by
    rw [← NNReal.coe_le_coe]
    norm_num [PrivateCoinAllLookupChallengeProbability.finiteRate,NativeFields.goldilocksModulus]
  have cast := ENNReal.coe_le_coe.mpr finite
  rw [PrivateCoinAllLookupChallengeProbability.finite_rate_coe] at cast
  simpa only [ENNReal.coe_add,ENNReal.coe_div (by positivity : (2 : NNReal)^131 ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^184 ≠ 0),ENNReal.coe_pow,ENNReal.coe_ofNat,ENNReal.coe_one] using cast

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsLookupFamily
