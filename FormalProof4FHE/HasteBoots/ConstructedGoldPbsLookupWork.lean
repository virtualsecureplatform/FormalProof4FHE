module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsRadixWork
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsLookupFailure
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsLookupFamily
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsLookupProofDomain
@[expose] public section

/-! Wrong-output bound of the calibrated native Goldilocks PBS verifier under
the honest-setup decoding, with the thirteen comparison lookups of the final
key-switch radix stage charged to specified work.

Added hypothesis, visible in the event: `Budgeted`, every accepted calibrated
run observed in the machine history has `switchingRepetitions ≤ 2^14`. This
public field is not constrained by acceptance; the bound is used only for the
serialization domain of the lookup proof (root list, scalar proof and terminal
payload below `2^64` bytes, `ConstructedGoldPbsLookupProofDomain.standard`).

Starting from `ConstructedGoldPbsRadixWork.Residual`, a failed comparison
lookup of a budgeted run is a canonical nonmember job of a rebuilt lookup
caller (`ConstructedGoldPbsLookupFailure.rebuilt_nonmember`), covered by
`ConstructedGoldPbsLookupFamily.covered`.

Charges, per unit of expected specified work:
* root-family hash event and non-root reference events: no new term (already charged);
* source batch openings of the lookup: no new term; they are failures of the
  registered final-coefficient batch target, charged once together with the
  NTT batch openings at `9/4096` on the `2^128` scale;
* seed order: `1/2^159`;
* scalar, equality, compression and reciprocal challenges:
  `PrivateCoinAllLookupChallengeProbability.rate ≤ 1/2^131 + 1/2^184`;
* helper single openings (final-helper parameter object, any profile):
  `OriginalHelperJointProbability.rate = 17/2^141 + 1/2^255 ≤ 1/2^136`.

Claimed: `lookup_cases`, `cases`, `wrongOutput_bound`, `wrongOutput_work_128`
for the event `Budgeted ∧ WrongOutput`, with `Residual` holding only a wrong
claimed accumulator (`BlindResidual`).
Not claimed: any bound for `Residual`; any bound for runs outside `Budgeted`;
binding of the bootstrapping-key roots. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsLookupWork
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


/-- Every accepted calibrated run observed in the machine history, at any
horizon, has `switchingRepetitions ≤ 2^14`. -/
def Budgeted (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (execution : Tape × World) : Prop :=
  ∀ fuel, ∀ witness : Run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    witness.ctx.switchingRepetitions.val ≤ 2^14

/-- A lookup challenge event outside the reference bad events. -/
def ChallengeCase (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input)
    (dummy : Digest) (execution : Tape × World) : Prop :=
  (∃ fuel, PrivateCoinAllLookupChallengeProbability.Event code publicData privateData dummy fuel execution) ∧
    ¬∃ fuel, PrivateCoinAllLookupChallengeProbability.Bad code publicData privateData dummy fuel execution

/-- A false final-helper single opening, for any profile, outside the root-family hash event. -/
def HelperCase (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World) : Prop :=
  OriginalHelperAnyProfile.Failure Memory code publicData privateData dummy (helperAnchor bundle)
      (NativeBrakedownCalibration.radius .goldilocks (helperRole .finalCoefficients)) execution ∧
    ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution

/-- Everything not yet bounded: a wrong-output witness under the honest setup
whose claimed accumulator is wrong. -/
def Residual (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ witness : Run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ reference, Decoded witness.ctx execution.2
        (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2 reference ∧
      ∃ (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
        (_ : (run (program witness.ctx witness.memory) execution.2).run.1 =
          .verification prior (.verification reached (.verification work (.done progress)))),
        BlindResidual witness.ctx reference

/-- The residual is a sub-event of the wrong-output event. -/
theorem residual_wrong (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (execution : Tape × World)
    (failed : Residual Memory bundle code publicData privateData execution) :
    WrongOutput Memory bundle code publicData privateData execution := by
  obtain ⟨fuel,witness,reference,decoded,_⟩ := failed
  exact ⟨fuel,witness,reference,decoded⟩

/-- Under the repetition budget, the residual of the radix layer is the
machine-history hash event, a charged event, a seed-order event, a lookup
challenge case, a final-helper opening case, a failure of the registered
final-coefficient batch target, or the residual with a wrong accumulator only. -/
theorem lookup_cases (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (budget : Budgeted Memory bundle code publicData privateData execution)
    (failed : ConstructedGoldPbsRadixWork.Residual Memory bundle code publicData privateData dummy execution) :
    (∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution) ∨
      (∃ fuel, Charged Memory bundle dummy (privateProgram code publicData execution.1 privateData fuel) execution.2) ∨
      (∃ fuel, PrivateCoinSeedOrderProbability.Bad code publicData privateData fuel execution) ∨
      ChallengeCase code publicData privateData dummy execution ∨
      HelperCase Memory bundle code publicData privateData dummy execution ∨
      PrivateCoinByteAnyProfile.Failure Memory code publicData privateData dummy
        (ClassicalGoldRoleBundle.target bundle (roleIndex .finalCoefficients)) execution ∨
      Residual Memory bundle code publicData privateData execution := by
  classical
  obtain ⟨fuel,⟨ctx,calibrated,memory,accepted,observed⟩,reference,decoded,prior,reached,work,progress,computed,blind | lookup⟩ := failed
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨fuel,⟨ctx,calibrated,memory,accepted,observed⟩,reference,decoded,prior,
      reached,work,progress,computed,blind⟩)))))
  · have small : ctx.switchingRepetitions.val ≤ 2^14 := budget fuel ⟨ctx,calibrated,memory,accepted,observed⟩
    subst calibrated
    have domain := ConstructedGoldPbsLookupProofDomain.standard ctx memory execution.2 prior reached work progress computed small
    obtain ⟨roots,caller,index,bad⟩ := ConstructedGoldPbsLookupFailure.rebuilt_nonmember ctx memory execution.2 prior reached work
      progress computed (privateProgram code publicData execution.1 privateData fuel) observed domain dummy lookup
    have family : ConstructedGoldPbsLookupFamily.Failure Memory ctx.bundle code publicData privateData dummy execution :=
      ⟨roots,_,fuel,caller,index,bad⟩
    by_cases root : ∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution
    · exact Or.inl root
    by_cases other : ∃ fuel, GlobalReferenceBad.OtherBad (privateProgram code publicData execution.1 privateData fuel) execution.2
    · obtain ⟨later,occurred⟩ := other
      exact Or.inr (Or.inl ⟨later,ConstructedGoldPbsRadixWork.other_charged Memory ctx.bundle dummy _ execution.2 occurred⟩)
    rcases ConstructedGoldPbsLookupFamily.covered Memory ctx.bundle code publicData privateData dummy execution family with
      hash | reference | seed | challenge | helper | batch
    · exact (root hash).elim
    · exact (other reference).elim
    · exact Or.inr (Or.inr (Or.inl seed))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨challenge,fun ⟨later,occurred⟩ =>
        occurred.elim (fun hash => root ⟨later,hash⟩) (fun reference => other ⟨later,reference⟩)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨helper,root⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl batch)))))

/-- Every budgeted wrong-output execution under the honest setup is the
machine-history hash event, a single-opening case outside it, an
equality-point case of the extraction, a charged event, an equality-point
event of the product ZeroCheck, a failure of the registered final-coefficient
batch target, a row-point event of an NTT link, a seed-order event, a lookup
challenge case, a final-helper opening case, or residual. -/
theorem cases (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (budget : Budgeted Memory bundle code publicData privateData execution)
    (failed : WrongOutput Memory bundle code publicData privateData execution) :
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
      Residual Memory bundle code publicData privateData execution := by
  rcases ConstructedGoldPbsRadixWork.cases Memory bundle code publicData privateData dummy execution failed with
    hash | openings | algebraic | charged | equality | batch | row | residual
  · exact Or.inl hash
  · exact Or.inr (Or.inl openings)
  · exact Or.inr (Or.inr (Or.inl algebraic))
  · exact Or.inr (Or.inr (Or.inr (Or.inl charged)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl equality))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (ConstructedGoldPbsNttOpenings.batchCase_failure Memory bundle code publicData privateData dummy execution batch))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl row))))))
  · rcases lookup_cases Memory bundle code publicData privateData dummy execution budget residual with
      hash | charged | seed | challenge | helper | batch | final
    · exact Or.inl hash
    · exact Or.inr (Or.inr (Or.inr (Or.inl charged)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl seed)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl challenge))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl helper)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl batch)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr final)))))))))

/-- The final-helper opening case is charged at the single-opening rate. -/
theorem helperCase_bound (coins : Measure Tape) (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution | HelperCase Memory bundle code publicData privateData dummy execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * OriginalHelperJointProbability.rate :=
  ConstructedGoldPbsLookupFamily.helper_bound Memory bundle code publicData privateData dummy coins

theorem helper_rate_le : OriginalHelperJointProbability.rate ≤ 1/(2 : ENNReal)^136 :=
  (le_add_self : OriginalHelperJointProbability.rate ≤ ConstructedGoldPbsOpeningWork.rate).trans
    ConstructedGoldPbsOpeningWork.rate_le

/-- Partial union bound for budgeted executions under the honest setup: the
terms of `ConstructedGoldPbsRadixWork.wrongOutput_bound`, with the batch term
taken as the registered final-coefficient batch target, plus the seed-order,
lookup-challenge and final-helper rates. No bound is claimed for the residual. -/
theorem wrongOutput_bound (coins : Measure Tape) (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution | Budgeted Memory bundle code publicData privateData execution ∧
        WrongOutput Memory bundle code publicData privateData execution} ≤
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
                    (coins.prod law) {execution | Residual Memory bundle code publicData privateData execution})))))) := by
  have cover : {execution | Budgeted Memory bundle code publicData privateData execution ∧
        WrongOutput Memory bundle code publicData privateData execution} ⊆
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
                          {execution | Residual Memory bundle code publicData privateData execution}))))))))) :=
    fun execution failed => cases Memory bundle code publicData privateData dummy execution failed.1 failed.2
  apply (measure_mono cover).trans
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

/-- The same statement at the `2^128` scale: the terms of
`ConstructedGoldPbsRadixWork.wrongOutput_work_128` plus `expectedWork/2^31`
(seed order), `expectedWork/2^3 + expectedWork/2^56` (lookup challenges) and
`expectedWork/2^8` (final-helper openings). The total work coefficient is
`1/2^3 + 2/2^8 + 9/4096 + 2/2^31 + 1/2^56 + 2/2^107 + 1/2^110 + 5/2^112 + 1/2^116 + 1/2^127`. -/
theorem wrongOutput_work_128 (coins : Measure Tape) (Memory : Type) (bundle : Bundle)
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (2 : ENNReal)^128 * (coins.prod law) {execution | Budgeted Memory bundle code publicData privateData execution ∧
        WrongOutput Memory bundle code publicData privateData execution} ≤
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
          {execution | Residual Memory bundle code publicData privateData execution} := by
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
                    (coins.prod law) {execution | Residual Memory bundle code publicData privateData execution}))))))) :=
      mul_le_mul' le_rfl (wrongOutput_bound coins Memory bundle code publicData privateData dummy)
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
        (2 : ENNReal)^128 * (coins.prod law) {execution | Residual Memory bundle code publicData privateData execution} := by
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
        (2 : ENNReal)^128 * (coins.prod law) {execution | Residual Memory bundle code publicData privateData execution} :=
      add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul' first le_rfl)
        (le_of_eq (by rw [scale 240 112 rfl]))) tail) product) (add_le_add links
          (PrivateCoinByteAnyProfile.scaled_lifetime_bound coins Memory code publicData privateData dummy
            (ClassicalGoldRoleBundle.target bundle (roleIndex .finalCoefficients))))) input) linear) seed) challenge) helper) le_rfl
    _ = _ := by
      simp only [div_eq_mul_inv]
      ring

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsLookupWork
