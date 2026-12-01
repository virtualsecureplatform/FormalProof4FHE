module
public import FormalProof4FHE.HasteBoots.IndexedHelperLookupLedger
public import FormalProof4FHE.HasteBoots.CanonicalAllLookupJointWorkBound
public import FormalProof4FHE.HasteBoots.PrivateCoinSeedOrderProbability
@[expose] public section

/-! At most two original helper parameter classes share one indexed source
and lookup/reference/hash ledger. Only helper residual costs are summed;
seed order, common hash/reference, scalar and source terms are paid once. -/
namespace FormalProof4FHE.HasteBoots.IndexedHelperLookupWork
open MeasureTheory
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction)
open InterpreterScalarLifetime (privateProgram)
open NativeRootMessage (Digest)
noncomputable section

def rate : ENNReal := 1/(2 : ENNReal)^159 +
  (1/(2 : ENNReal)^159 + (PrivateCoinSharedHash.rate+PrivateCoinAllLookupChallengeProbability.rate) +
    (2*OriginalHelperJointProbability.rate+IndexedSourceJointProbability.rate))

def finiteRate : NNReal := 1/2^159 +
  (1/2^159+(1/2^159+PrivateCoinAllLookupChallengeProbability.finiteRate)+
    (2*(17/2^141+1/2^255)+(17/2^141+17/2^141+1/2^255)))

theorem finite_rate_coe : (finiteRate : ENNReal) = rate := by
  simp only [finiteRate,rate,PrivateCoinSharedHash.rate,OriginalHelperJointProbability.rate,
    IndexedSourceJointProbability.rate,AdaptiveBatchFieldKernel.rate,AdaptiveBatchColumnKernel.rate,
    ENNReal.coe_add,ENNReal.coe_mul,PrivateCoinAllLookupChallengeProbability.finite_rate_coe,
    ENNReal.coe_div (by positivity : (2 : NNReal)^159 ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^141 ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^255 ≠ 0),
    ENNReal.coe_pow,ENNReal.coe_ofNat,ENNReal.coe_one]

theorem rate_le_128 : rate ≤ 1/(2 : ENNReal)^128 := by
  have finite : finiteRate ≤ 1/(2 : NNReal)^128 := by
    rw [← NNReal.coe_le_coe]
    norm_num [finiteRate,PrivateCoinAllLookupChallengeProbability.finiteRate,NativeFields.goldilocksModulus]
  have cast := ENNReal.coe_le_coe.mpr finite
  rw [finite_rate_coe] at cast
  simpa only [ENNReal.coe_div (by positivity : (2 : NNReal)^128 ≠ 0),ENNReal.coe_pow,ENNReal.coe_ofNat,ENNReal.coe_one] using cast

theorem helper_bound {H : Type} [Fintype H] (Memory : Type) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest)
    (helper : H → NativeGoldPcsExecution.Context) (origin : (h : H) → CacheBackedSingleOpening.Origin (helper h))
    (role : H → NativeBrakedownCalibration.Role) (admitted : ∀ h, SingleOpeningCalibration.Matches (helper h) (role h))
    (width : ∀ h, 3 ≤ (helper h).parameters.width.val) (coins : Measure Tape) :
    (coins.prod law) {execution : Tape × World | (∃ fuel h, SingleOpeningLifetimeSoundness.Failure Memory dummy (helper h)
      (NativeBrakedownCalibration.radius .goldilocks (role h))
      (SingleOpeningLifetimeSoundness.clean (privateProgram code publicData execution.1 privateData fuel)) id OracleProgramMachine.step execution.2) ∧
      ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * ((Fintype.card H : ENNReal)*OriginalHelperJointProbability.rate) := by
  have union : {execution : Tape × World | (∃ fuel h, SingleOpeningLifetimeSoundness.Failure Memory dummy (helper h)
      (NativeBrakedownCalibration.radius .goldilocks (role h))
      (SingleOpeningLifetimeSoundness.clean (privateProgram code publicData execution.1 privateData fuel)) id OracleProgramMachine.step execution.2) ∧
      ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} =
      ⋃ h, {execution : Tape × World | (∃ fuel, SingleOpeningLifetimeSoundness.Failure Memory dummy (helper h)
        (NativeBrakedownCalibration.radius .goldilocks (role h))
        (SingleOpeningLifetimeSoundness.clean (privateProgram code publicData execution.1 privateData fuel)) id OracleProgramMachine.step execution.2) ∧
        ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} := by
    ext execution
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
    constructor
    · rintro ⟨⟨fuel,h,occurred⟩,safe⟩; exact ⟨h,⟨fuel,occurred⟩,safe⟩
    · rintro ⟨h,⟨fuel,occurred⟩,safe⟩; exact ⟨⟨fuel,h,occurred⟩,safe⟩
  rw [union]
  apply (measure_iUnion_fintype_le (coins.prod law) _).trans
  calc
    _ ≤ ∑ h : H, PrivateCoinByteWork.expectedWork coins code publicData privateData * OriginalHelperJointProbability.rate :=
      Finset.sum_le_sum (fun h _ => OriginalHelperJointProbability.original_bound Memory coins code publicData privateData dummy
        (helper h) (origin h) (role h) (admitted h) (width h))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ac_rfl

variable {H I : Type} [Fintype H] (HelperMemory SourceMemory : Type) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy profile : Digest)
    (helper : H → NativeGoldPcsExecution.Context) (helperOrigin : (h : H) → CacheBackedSingleOpening.Origin (helper h))
    (helperRole : H → NativeBrakedownCalibration.Role) (helperAdmitted : ∀ h, SingleOpeningCalibration.Matches (helper h) (helperRole h))
    (helperWidth : ∀ h, 3 ≤ (helper h).parameters.width.val) (classes : Fintype.card H ≤ 2)
    (source : I → NativeGoldBatchPcsProgram.Context) (sourceOrigin : (i : I) → CacheBackedCodeOrigin.Origin (source i))
    (sourceRole : I → NativeBrakedownCalibration.Role) (sourceAdmitted : ∀ i, NativeGoldBatchCalibration.Matches (source i) (sourceRole i))
    (profiles : ∀ i, (source i).parent.profile = profile) (coins : Measure Tape)

include helperOrigin helperAdmitted helperWidth classes sourceAdmitted profiles

theorem residual_bound :
    (coins.prod law) {execution | (∃ fuel, IndexedHelperLookupLedger.Opening HelperMemory SourceMemory code publicData privateData dummy
      helper source sourceOrigin (fun h => NativeBrakedownCalibration.radius .goldilocks (helperRole h))
      (fun i => NativeBrakedownCalibration.radius .goldilocks (sourceRole i)) fuel execution) ∧
      (¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution) ∧
      ¬PrivateCoinSharedHash.Other code publicData privateData execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData *
        (2*OriginalHelperJointProbability.rate+IndexedSourceJointProbability.rate) := by
  have included : {execution | (∃ fuel, IndexedHelperLookupLedger.Opening HelperMemory SourceMemory code publicData privateData dummy
      helper source sourceOrigin (fun h => NativeBrakedownCalibration.radius .goldilocks (helperRole h))
      (fun i => NativeBrakedownCalibration.radius .goldilocks (sourceRole i)) fuel execution) ∧
      (¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution) ∧
      ¬PrivateCoinSharedHash.Other code publicData privateData execution} ⊆
      {execution : Tape × World | (∃ fuel h, SingleOpeningLifetimeSoundness.Failure HelperMemory dummy (helper h)
        (NativeBrakedownCalibration.radius .goldilocks (helperRole h))
        (SingleOpeningLifetimeSoundness.clean (privateProgram code publicData execution.1 privateData fuel)) id OracleProgramMachine.step execution.2) ∧
        ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} ∪
      {execution | IndexedSourceFieldReduction.Failure SourceMemory code publicData privateData dummy source sourceOrigin sourceRole execution ∧
        ¬∃ fuel, AdaptiveBatchFieldLifetime.Bad code publicData privateData dummy fuel execution} := by
    rintro execution ⟨⟨fuel,⟨h,single⟩ | ⟨i,batch⟩⟩,safe,other⟩
    · exact Or.inl ⟨⟨fuel,h,single⟩,safe⟩
    · right
      refine ⟨⟨fuel,i,batch⟩,?_⟩
      rintro ⟨later,root | bad⟩
      · exact safe ⟨later,root⟩
      · exact other ⟨later,bad⟩
  have helperBound := (helper_bound HelperMemory code publicData privateData dummy helper helperOrigin helperRole helperAdmitted helperWidth coins).trans
    (mul_le_mul' le_rfl (mul_le_mul' (Nat.cast_le.mpr classes) le_rfl))
  have bounded := (measure_mono included).trans ((measure_union_le _ _).trans (add_le_add helperBound
    (IndexedSourceJointProbability.safe_bound SourceMemory code publicData privateData dummy profile source sourceOrigin sourceRole coins sourceAdmitted profiles)))
  exact bounded.trans (le_of_eq (mul_add _ _ _).symm)

theorem bound :
    (coins.prod law) {execution | (∃ fuel, PrivateCoinSeedOrderProbability.Bad code publicData privateData fuel execution) ∨
      (∃ fuel, PrivateCoinAllLookupChallengeProbability.Event code publicData privateData dummy fuel execution) ∨
      (∃ fuel, GlobalReferenceBad.Bad (privateProgram code publicData execution.1 privateData fuel) dummy execution.2) ∨
      IndexedHelperLookupLedger.Pcs HelperMemory SourceMemory code publicData privateData dummy helper source sourceOrigin
        (fun h => NativeBrakedownCalibration.radius .goldilocks (helperRole h))
        (fun i => NativeBrakedownCalibration.radius .goldilocks (sourceRole i)) execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * rate := by
  have ledger := (IndexedHelperLookupLedger.bound HelperMemory SourceMemory code publicData privateData dummy helper source sourceOrigin
    (fun h => NativeBrakedownCalibration.radius .goldilocks (helperRole h))
    (fun i => NativeBrakedownCalibration.radius .goldilocks (sourceRole i)) coins).trans
    (add_le_add (add_le_add (PrivateCoinReferenceProbability.lifetime_le_159 coins code publicData privateData)
      (residual_bound HelperMemory SourceMemory code publicData privateData dummy profile helper helperOrigin helperRole helperAdmitted helperWidth classes
        source sourceOrigin sourceRole sourceAdmitted profiles coins)) le_rfl)
  have included : {execution | (∃ fuel, PrivateCoinSeedOrderProbability.Bad code publicData privateData fuel execution) ∨
      (∃ fuel, PrivateCoinAllLookupChallengeProbability.Event code publicData privateData dummy fuel execution) ∨
      (∃ fuel, GlobalReferenceBad.Bad (privateProgram code publicData execution.1 privateData fuel) dummy execution.2) ∨
      IndexedHelperLookupLedger.Pcs HelperMemory SourceMemory code publicData privateData dummy helper source sourceOrigin
        (fun h => NativeBrakedownCalibration.radius .goldilocks (helperRole h))
        (fun i => NativeBrakedownCalibration.radius .goldilocks (sourceRole i)) execution} ⊆
      {execution | ∃ fuel, PrivateCoinSeedOrderProbability.Bad code publicData privateData fuel execution} ∪
      {execution | (∃ fuel, PrivateCoinAllLookupChallengeProbability.Event code publicData privateData dummy fuel execution) ∨
        (∃ fuel, GlobalReferenceBad.Bad (privateProgram code publicData execution.1 privateData fuel) dummy execution.2) ∨
        IndexedHelperLookupLedger.Pcs HelperMemory SourceMemory code publicData privateData dummy helper source sourceOrigin
          (fun h => NativeBrakedownCalibration.radius .goldilocks (helperRole h))
          (fun i => NativeBrakedownCalibration.radius .goldilocks (sourceRole i)) execution} := fun _ event => event
  have together := (measure_mono included).trans ((measure_union_le _ _).trans (add_le_add
    (PrivateCoinSeedOrderProbability.lifetime_le_159 coins code publicData privateData) ledger))
  exact together.trans (le_of_eq (by simp only [rate,mul_add]; ac_rfl))

end
end FormalProof4FHE.HasteBoots.IndexedHelperLookupWork
