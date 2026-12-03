module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsLookupWork
@[expose] public section

/-! The union bound of `ConstructedGoldPbsLookupWork` for an arbitrary
covered event and residual.

Claimed: `covered` (the event `Budgeted ∧ WrongOutput` is covered with the
residual of `ConstructedGoldPbsLookupWork`), and `bound`, `work_128`: every
event covered by the charged events of `ConstructedGoldPbsLookupWork.cases`
and a residual set has the bounds of `wrongOutput_bound` and
`wrongOutput_work_128` with that residual. The proofs are those of
`ConstructedGoldPbsLookupWork`, with the event and residual as parameters.

Not claimed: any new charge or any bound for a residual. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsCoverWork
open ConstructedGoldPbsLookupWork (Budgeted ChallengeCase HelperCase helperCase_bound helper_rate_le)
open ConstructedGoldPbsRadixWork (Charged linearRate)
open ConstructedGoldNativeLookupAllocation (helperRole)
open ConstructedGoldPbsLookupFamily (helperAnchor)
open ClassicalGoldRoleBundle (roleIndex)
open ConstructedGoldPbsRadixSplit (WrongLookup)
open ConstructedGoldPbsInputOpening (InputCase)
open ConstructedGoldPbsLinearOpening (LinearCase)
open ConstructedGoldPbsInputWork (inputRate)
open ConstructedGoldPbsOpeningWork (target)
open ConstructedGoldPbsExperiment (Run)
open ConstructedGoldPbsSetupResidual (Decoded WrongOutput)
open ConstructedGoldPbsStageSplit (BlindResidual)
open ConstructedGoldPbsNttSplit (read)
open ConstructedGoldPbsNttOpenings (BatchCase)
open ConstructedGoldPbsNttWork (RowCase compressionRate)
open ConstructedGoldPbsProductEqualityWork (EqualityEvent Case)
open ConstructedGoldPbsOpeningWork (OpeningCase)
open ConstructedGoldPbsProductOpeningWork (ProductCase)
open ConstructedGoldPbsAlgebraicWork (AlgebraicCase)
open ConstructedGoldPbsProductWork (productRate productRate_le)
open NativeGoldKeySwitchTableDecoder (decodeTables)
open ClassicalGoldRoleBundle (Bundle)
open ConstructedGoldClassicalStandardEntry (program original)
open ConstructedGoldClassicalKeySwitchEntry (Prefix nativeContext)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open OracleProgram (Program bind run)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction State)
open InterpreterScalarLifetime (privateProgram)
open MeasureTheory
noncomputable section

/-- Every execution of `event` is in a charged event of
`ConstructedGoldPbsLookupWork.cases` or in `residual`. -/
def Covered (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (event residual : Set (Tape × World)) : Prop :=
  ∀ execution ∈ event,
    (∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution) ∨
      ((OpeningCase Memory bundle code publicData privateData dummy execution ∨
          ProductCase Memory bundle code publicData privateData dummy execution ∨
          InputCase Memory bundle code publicData privateData dummy execution ∨
          LinearCase Memory bundle code publicData privateData dummy execution) ∧
        ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution) ∨
      AlgebraicCase Memory bundle decodeTables code publicData privateData dummy execution ∨
      (∃ fuel, Charged Memory bundle dummy (privateProgram code publicData execution.1 privateData fuel) execution.2) ∨
      Case Memory bundle code publicData privateData dummy (EqualityEvent Memory dummy) execution ∨
      PrivateCoinByteAnyProfile.Failure Memory code publicData privateData dummy
        (ClassicalGoldRoleBundle.target bundle (roleIndex .finalCoefficients)) execution ∨
      RowCase bundle code publicData privateData dummy execution ∨
      (∃ fuel, PrivateCoinSeedOrderProbability.Bad code publicData privateData fuel execution) ∨
      ChallengeCase code publicData privateData dummy execution ∨
      HelperCase Memory bundle code publicData privateData dummy execution ∨
      execution ∈ residual

/-- The wrong-output event of budgeted executions is covered with the residual of `ConstructedGoldPbsLookupWork`. -/
theorem covered (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    Covered Memory bundle code publicData privateData dummy
      {execution | Budgeted Memory bundle code publicData privateData execution ∧
        WrongOutput Memory bundle code publicData privateData execution}
      {execution | ConstructedGoldPbsLookupWork.Residual Memory bundle code publicData privateData execution} :=
  fun execution failed => ConstructedGoldPbsLookupWork.cases Memory bundle code publicData privateData dummy execution failed.1 failed.2

/-- The partial union bound of `ConstructedGoldPbsLookupWork.wrongOutput_bound` for any covered event. -/
theorem bound (coins : Measure Tape) (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest)
    (event residual : Set (Tape × World))
    (cover : Covered Memory bundle code publicData privateData dummy event residual) :
    (coins.prod law) event ≤
      (ConstructedGoldPbsAlgebraicWork.rate + ConstructedGoldPbsTailWork.rate) *
          PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (productRate + 1/(2 : ENNReal)^240) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        ((compressionRate + NativeGoldNttRowKernel.rate 1 4) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
          (coins.prod law) {execution | PrivateCoinByteAnyProfile.Failure Memory code publicData privateData dummy
        (ClassicalGoldRoleBundle.target bundle (roleIndex .finalCoefficients)) execution} +
          (inputRate * PrivateCoinByteWork.expectedWork coins code publicData privateData +
            (linearRate * PrivateCoinByteWork.expectedWork coins code publicData privateData +
              (1/(2 : ENNReal)^159 * PrivateCoinByteWork.expectedWork coins code publicData privateData +
                (PrivateCoinAllLookupChallengeProbability.rate * PrivateCoinByteWork.expectedWork coins code publicData privateData +
                  (OriginalHelperJointProbability.rate * PrivateCoinByteWork.expectedWork coins code publicData privateData +
                    (coins.prod law) residual)))))) := by
  have covered : event ⊆
      {execution | ∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} ∪
        ({execution | (OpeningCase Memory bundle code publicData privateData dummy execution ∨
          ProductCase Memory bundle code publicData privateData dummy execution ∨
          InputCase Memory bundle code publicData privateData dummy execution ∨
          LinearCase Memory bundle code publicData privateData dummy execution) ∧
        ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} ∪
          ({execution | AlgebraicCase Memory bundle decodeTables code publicData privateData dummy execution} ∪
            ({execution : Tape × World |
                ∃ fuel, Charged Memory bundle dummy (privateProgram code publicData execution.1 privateData fuel) execution.2} ∪
              ({execution | Case Memory bundle code publicData privateData dummy (EqualityEvent Memory dummy) execution} ∪
                ({execution | PrivateCoinByteAnyProfile.Failure Memory code publicData privateData dummy
        (ClassicalGoldRoleBundle.target bundle (roleIndex .finalCoefficients)) execution} ∪
                  ({execution | RowCase bundle code publicData privateData dummy execution} ∪
                    ({execution | ∃ fuel, PrivateCoinSeedOrderProbability.Bad code publicData privateData fuel execution} ∪
                      ({execution | ChallengeCase code publicData privateData dummy execution} ∪
                        ({execution | HelperCase Memory bundle code publicData privateData dummy execution} ∪
                          residual))))))))) :=
    fun execution member => cover execution member
  apply (measure_mono covered).trans
  apply (measure_union_le _ _).trans
  apply (add_le_add (PrivateCoinSharedHash.lifetime_bound coins code publicData privateData dummy)
    ((measure_union_le _ _).trans (add_le_add
      (ConstructedGoldPbsRadixWork.joint_bound coins Memory bundle code publicData privateData dummy)
      ((measure_union_le _ _).trans (add_le_add
        (ConstructedGoldPbsAlgebraicWork.algebraicCase_bound coins Memory bundle decodeTables code publicData privateData dummy)
        ((measure_union_le _ _).trans (add_le_add
          (ConstructedGoldPbsRadixWork.charged_bound coins Memory bundle code publicData privateData dummy)
          ((measure_union_le _ _).trans (add_le_add
            (ConstructedGoldPbsProductEqualityWork.equalityCase_bound coins Memory bundle code publicData privateData dummy)
            ((measure_union_le _ _).trans (add_le_add le_rfl
              ((measure_union_le _ _).trans (add_le_add
                (NativeGoldNttRowKernel.lifetime_bound (read bundle dummy) 10 1 4 coins code publicData privateData dummy)
                ((measure_union_le _ _).trans (add_le_add
                  (PrivateCoinSeedOrderProbability.lifetime_le_159 coins code publicData privateData)
                  ((measure_union_le _ _).trans (add_le_add
                    (PrivateCoinAllLookupChallengeProbability.safe_bound coins code publicData privateData dummy)
                    ((measure_union_le _ _).trans (add_le_add
                      (helperCase_bound coins Memory bundle code publicData privateData dummy)
                      le_rfl))))))))))))))))))).trans
  exact le_of_eq (by
    simp only [ConstructedGoldPbsAlgebraicWork.rate,ConstructedGoldPbsOpeningWork.rate,ConstructedGoldPbsResidualWork.rate,
      ConstructedGoldPbsRadixWork.linearRate]
    ring)

/-- The `2^128`-scale bound of `ConstructedGoldPbsLookupWork.wrongOutput_work_128` for any covered event. -/
theorem work_128 (coins : Measure Tape) (Memory : Type) (bundle : Bundle)
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest)
    (event residual : Set (Tape × World))
    (cover : Covered Memory bundle code publicData privateData dummy event residual) :
    (2 : ENNReal)^128 * (coins.prod law) event ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^8 +
        PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^112 +
        (PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^112 +
          (PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^107 +
            PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^31)) +
        (PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^112 +
          (PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^112 +
            PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^107)) +
        (PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^110 +
          PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^127 +
          (9/4096 : ENNReal) * PrivateCoinByteWork.expectedWork coins code publicData privateData) +
        PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^116 +
        PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^112 +
        PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^31 +
        (PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^3 + PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^56) +
        PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^8 +
        (2 : ENNReal)^128 * (coins.prod law)
          residual := by
  have scale (low high : ℕ) (split : low = 128+high) : (2 : ENNReal)^128 * (1/(2 : ENNReal)^low) = (2^high : ENNReal)⁻¹ := by
    subst split
    rw [one_div,pow_add,ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]
  have first : (2 : ENNReal)^128 * ConstructedGoldPbsOpeningWork.rate ≤ (2^8 : ENNReal)⁻¹ :=
    (mul_le_mul' le_rfl ConstructedGoldPbsOpeningWork.rate_le).trans (le_of_eq (scale 136 8 rfl))
  have tail : (2 : ENNReal)^128 * (ConstructedGoldPbsTailWork.rate *
        PrivateCoinByteWork.expectedWork coins code publicData privateData) ≤
      (2^112 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        ((2^107 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData +
          (2^31 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData) := by
    calc
      _ ≤ (2 : ENNReal)^128 * ((1/(2 : ENNReal)^240 + (1/(2 : ENNReal)^235 + 1/(2 : ENNReal)^159)) *
          PrivateCoinByteWork.expectedWork coins code publicData privateData) :=
        mul_le_mul' le_rfl (mul_le_mul' ConstructedGoldPbsTailWork.rate_le le_rfl)
      _ = ((2 : ENNReal)^128 * (1/(2 : ENNReal)^240)) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
          (((2 : ENNReal)^128 * (1/(2 : ENNReal)^235)) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
            ((2 : ENNReal)^128 * (1/(2 : ENNReal)^159)) * PrivateCoinByteWork.expectedWork coins code publicData privateData) := by
        ring
      _ = _ := by rw [scale 240 112 rfl,scale 235 107 rfl,scale 159 31 rfl]
  have product : (2 : ENNReal)^128 * ((productRate + 1/(2 : ENNReal)^240) *
        PrivateCoinByteWork.expectedWork coins code publicData privateData) ≤
      (2^112 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        ((2^112 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData +
          (2^107 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData) := by
    calc
      _ ≤ (2 : ENNReal)^128 * (((1/(2 : ENNReal)^240 + 1/(2 : ENNReal)^235) + 1/(2 : ENNReal)^240) *
          PrivateCoinByteWork.expectedWork coins code publicData privateData) :=
        mul_le_mul' le_rfl (mul_le_mul' (add_le_add productRate_le le_rfl) le_rfl)
      _ = ((2 : ENNReal)^128 * (1/(2 : ENNReal)^240)) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
          (((2 : ENNReal)^128 * (1/(2 : ENNReal)^240)) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
            ((2 : ENNReal)^128 * (1/(2 : ENNReal)^235)) * PrivateCoinByteWork.expectedWork coins code publicData privateData) := by
        ring
      _ = _ := by rw [scale 240 112 rfl,scale 235 107 rfl]
  have links : (2 : ENNReal)^128 * ((compressionRate + NativeGoldNttRowKernel.rate 1 4) *
        PrivateCoinByteWork.expectedWork coins code publicData privateData) ≤
      (2^110 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (2^127 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData := by
    calc
      _ ≤ (2 : ENNReal)^128 * ((1/(2 : ENNReal)^238 + 1/(2 : ENNReal)^255) *
          PrivateCoinByteWork.expectedWork coins code publicData privateData) :=
        mul_le_mul' le_rfl (mul_le_mul' (add_le_add NativeGoldNttCompressionKernel.production_rate
          NativeGoldNttRowKernel.production_rate) le_rfl)
      _ = ((2 : ENNReal)^128 * (1/(2 : ENNReal)^238)) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
          ((2 : ENNReal)^128 * (1/(2 : ENNReal)^255)) * PrivateCoinByteWork.expectedWork coins code publicData privateData := by
        ring
      _ = _ := by rw [scale 238 110 rfl,scale 255 127 rfl]
  have input : (2 : ENNReal)^128 * (inputRate * PrivateCoinByteWork.expectedWork coins code publicData privateData) ≤
      (2^116 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData := by
    calc
      _ ≤ (2 : ENNReal)^128 * ((1/(2 : ENNReal)^244) * PrivateCoinByteWork.expectedWork coins code publicData privateData) :=
        mul_le_mul' le_rfl (mul_le_mul' NativeGoldKeySwitchInputKernel.rate_bound le_rfl)
      _ = ((2 : ENNReal)^128 * (1/(2 : ENNReal)^244)) * PrivateCoinByteWork.expectedWork coins code publicData privateData := by
        ring
      _ = _ := by rw [scale 244 116 rfl]
  have linear : (2 : ENNReal)^128 * (linearRate * PrivateCoinByteWork.expectedWork coins code publicData privateData) ≤
      (2^112 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData := by
    calc
      _ ≤ (2 : ENNReal)^128 * ((1/(2 : ENNReal)^240) * PrivateCoinByteWork.expectedWork coins code publicData privateData) :=
        mul_le_mul' le_rfl (mul_le_mul' ConstructedGoldPbsLinearKernel.rate_bound le_rfl)
      _ = ((2 : ENNReal)^128 * (1/(2 : ENNReal)^240)) * PrivateCoinByteWork.expectedWork coins code publicData privateData := by
        ring
      _ = _ := by rw [scale 240 112 rfl]
  have seed : (2 : ENNReal)^128 * (1/(2 : ENNReal)^159 * PrivateCoinByteWork.expectedWork coins code publicData privateData) ≤
      (2^31 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData :=
    le_of_eq (by rw [← mul_assoc,scale 159 31 rfl])
  have challenge : (2 : ENNReal)^128 * (PrivateCoinAllLookupChallengeProbability.rate * PrivateCoinByteWork.expectedWork coins code publicData privateData) ≤
      (2^3 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData + (2^56 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData := by
    calc
      _ ≤ (2 : ENNReal)^128 * ((1/(2 : ENNReal)^131 + 1/(2 : ENNReal)^184) * PrivateCoinByteWork.expectedWork coins code publicData privateData) :=
        mul_le_mul' le_rfl (mul_le_mul' ConstructedGoldPbsLookupFamily.challenge_rate_le le_rfl)
      _ = ((2 : ENNReal)^128 * (1/(2 : ENNReal)^131)) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
          ((2 : ENNReal)^128 * (1/(2 : ENNReal)^184)) * PrivateCoinByteWork.expectedWork coins code publicData privateData := by
        ring
      _ = _ := by rw [scale 131 3 rfl,scale 184 56 rfl]
  have helper : (2 : ENNReal)^128 * (OriginalHelperJointProbability.rate * PrivateCoinByteWork.expectedWork coins code publicData privateData) ≤
      (2^8 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData := by
    calc
      _ ≤ (2 : ENNReal)^128 * ((1/(2 : ENNReal)^136) * PrivateCoinByteWork.expectedWork coins code publicData privateData) :=
        mul_le_mul' le_rfl (mul_le_mul' helper_rate_le le_rfl)
      _ = ((2 : ENNReal)^128 * (1/(2 : ENNReal)^136)) * PrivateCoinByteWork.expectedWork coins code publicData privateData := by
        ring
      _ = _ := by rw [scale 136 8 rfl]
  calc
    _ ≤ (2 : ENNReal)^128 * ((ConstructedGoldPbsAlgebraicWork.rate + ConstructedGoldPbsTailWork.rate) *
          PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (productRate + 1/(2 : ENNReal)^240) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        ((compressionRate + NativeGoldNttRowKernel.rate 1 4) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
          (coins.prod law) {execution | PrivateCoinByteAnyProfile.Failure Memory code publicData privateData dummy
            (ClassicalGoldRoleBundle.target bundle (roleIndex .finalCoefficients)) execution} +
          (inputRate * PrivateCoinByteWork.expectedWork coins code publicData privateData +
            (linearRate * PrivateCoinByteWork.expectedWork coins code publicData privateData +
              (1/(2 : ENNReal)^159 * PrivateCoinByteWork.expectedWork coins code publicData privateData +
                (PrivateCoinAllLookupChallengeProbability.rate * PrivateCoinByteWork.expectedWork coins code publicData privateData +
                  (OriginalHelperJointProbability.rate * PrivateCoinByteWork.expectedWork coins code publicData privateData +
                    (coins.prod law) residual))))))) :=
      mul_le_mul' le_rfl (bound coins Memory bundle code publicData privateData dummy event residual cover)
    _ = ((2 : ENNReal)^128 * ConstructedGoldPbsOpeningWork.rate) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        ((2 : ENNReal)^128 * (1/(2 : ENNReal)^240)) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (2 : ENNReal)^128 * (ConstructedGoldPbsTailWork.rate * PrivateCoinByteWork.expectedWork coins code publicData privateData) +
        (2 : ENNReal)^128 * ((productRate + 1/(2 : ENNReal)^240) *
          PrivateCoinByteWork.expectedWork coins code publicData privateData) +
        ((2 : ENNReal)^128 * ((compressionRate + NativeGoldNttRowKernel.rate 1 4) *
            PrivateCoinByteWork.expectedWork coins code publicData privateData) +
          (2 : ENNReal)^128 * (coins.prod law) {execution | PrivateCoinByteAnyProfile.Failure Memory code publicData privateData dummy
            (ClassicalGoldRoleBundle.target bundle (roleIndex .finalCoefficients)) execution}) +
        (2 : ENNReal)^128 * (inputRate * PrivateCoinByteWork.expectedWork coins code publicData privateData) +
        (2 : ENNReal)^128 * (linearRate * PrivateCoinByteWork.expectedWork coins code publicData privateData) +
        (2 : ENNReal)^128 * (1/(2 : ENNReal)^159 * PrivateCoinByteWork.expectedWork coins code publicData privateData) +
        (2 : ENNReal)^128 * (PrivateCoinAllLookupChallengeProbability.rate * PrivateCoinByteWork.expectedWork coins code publicData privateData) +
        (2 : ENNReal)^128 * (OriginalHelperJointProbability.rate * PrivateCoinByteWork.expectedWork coins code publicData privateData) +
        (2 : ENNReal)^128 * (coins.prod law) residual := by
      simp only [ConstructedGoldPbsAlgebraicWork.rate]
      ring
    _ ≤ (2^8 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (2^112 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        ((2^112 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData +
          ((2^107 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData +
            (2^31 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData)) +
        ((2^112 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData +
          ((2^112 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData +
            (2^107 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData)) +
        ((2^110 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData +
            (2^127 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData +
          (9/4096 : ENNReal) * PrivateCoinByteWork.expectedWork coins code publicData privateData) +
        (2^116 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (2^112 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (2^31 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        ((2^3 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData + (2^56 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData) +
        (2^8 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (2 : ENNReal)^128 * (coins.prod law) residual :=
      add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul' first le_rfl)
        (le_of_eq (by rw [scale 240 112 rfl]))) tail) product) (add_le_add links
          (PrivateCoinByteAnyProfile.scaled_lifetime_bound coins Memory code publicData privateData dummy
            (ClassicalGoldRoleBundle.target bundle (roleIndex .finalCoefficients))))) input) linear) seed) challenge) helper) le_rfl
    _ = _ := by
      simp only [div_eq_mul_inv]
      ring

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsCoverWork
