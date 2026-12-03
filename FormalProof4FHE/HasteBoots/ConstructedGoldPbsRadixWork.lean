module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsInputWork
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsLinearSplit
@[expose] public section

/-! Wrong-output bound of the calibrated native Goldilocks PBS verifier under
the honest-setup decoding, with the radix linear relations of the final key
switch charged to specified work.

Starting from `ConstructedGoldPbsInputWork.Residual`,
`ConstructedGoldPbsLinearSplit.linear_split` removes `WrongReconstruction`.

Charges added here, per unit of expected specified work:
* opening errors of the 28 single openings of the linear check: no new term;
  they are failures of the single-opening family already charged for the
  extraction, the 27 product openings and the known input (`joint_bound`,
  same parameter object, same rate);
* common-query points of the linear check: `(7/q)^4 ≤ 1/2^240`
  (`ConstructedGoldPbsLinearKernel`). Its receipt and context events are the
  non-root reference events already charged (`Charged`).

Claimed: the pointwise split `residual_cases`, `cases`, the joint bounds
`joint_bound` and `charged_bound`, and the two wrong-output bounds with the
smaller `Residual`.
Not claimed: any bound for `Residual` (wrong claimed accumulator; a failed
comparison lookup on the machine-history candidate tables); binding of the
bootstrapping-key roots. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsRadixWork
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

/-- Rate of the common-query hazard of the radix linear check: `(7/q)^4`. -/
def linearRate : ENNReal := ConstructedGoldPbsLinearKernel.rate

/-- A common-query hazard of the radix linear check at some position, or the
charged event of the known-input layer. The non-root reference event appears once. -/
def Charged (Memory : Type) (bundle : Bundle) (dummy : Digest) (machine : Program State) (world : World) : Prop :=
  (∃ position, ConstructedGoldPbsLinearKernel.Hazard machine bundle Memory dummy position world) ∨
    ConstructedGoldPbsInputWork.Charged Memory bundle dummy machine world

theorem other_charged (Memory : Type) (bundle : Bundle) (dummy : Digest) (machine : Program State) (world : World)
    (other : GlobalReferenceBad.OtherBad machine world) : Charged Memory bundle dummy machine world :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr other))))))

theorem charged_continued (Memory : Type) (bundle : Bundle) (dummy : Digest) (machine : Program State)
    (next : State → Program State) (world : World) (occurred : Charged Memory bundle dummy machine world) :
    Charged Memory bundle dummy (bind machine next) world := by
  by_cases other : GlobalReferenceBad.OtherBad (bind machine next) world
  · exact other_charged Memory bundle dummy _ world other
  rcases occurred with ⟨position,hazard⟩ | links
  · exact Or.inl ⟨position,ConstructedGoldPbsLinearKernel.hazard_continued next hazard
      (fun coverage => other (Or.inr (Or.inr (Or.inl coverage))))
      (fun collision => other (Or.inr (Or.inr (Or.inr collision))))
      (fun context => other (Or.inr (Or.inl context)))⟩
  · exact Or.inr (ConstructedGoldPbsInputWork.charged_continued Memory bundle dummy machine next world links)

/-- Everything not yet bounded: a wrong-output witness under the honest setup
with a wrong claimed accumulator or a failed comparison lookup on the
candidate tables of the machine history. -/
def Residual (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ witness : Run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ reference, Decoded witness.ctx execution.2
        (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2 reference ∧
      ∃ (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
        (_ : (run (program witness.ctx witness.memory) execution.2).run.1 =
          .verification prior (.verification reached (.verification work (.done progress)))),
        BlindResidual witness.ctx reference ∨
          WrongLookup bundle dummy execution.2
            (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2
            (nativeContext (original witness.ctx) prior).front.input.proof.coefficients.val
            (nativeContext (original witness.ctx) prior).front.input.proof.decomposition.borrowRoots.val

/-- The residual is a sub-event of the wrong-output event. -/
theorem residual_wrong (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : Residual Memory bundle code publicData privateData dummy execution) :
    WrongOutput Memory bundle code publicData privateData execution := by
  obtain ⟨fuel,witness,reference,decoded,_⟩ := failed
  exact ⟨fuel,witness,reference,decoded⟩

/-- The residual of the known-input layer is the machine-history hash event,
an opening error of a linear opening, a charged event, or the residual
without the radix linear relations. -/
theorem residual_cases (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : ConstructedGoldPbsInputWork.Residual Memory bundle code publicData privateData dummy execution) :
    (∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution) ∨
      LinearCase Memory bundle code publicData privateData dummy execution ∨
      (∃ fuel, Charged Memory bundle dummy (privateProgram code publicData execution.1 privateData fuel) execution.2) ∨
      Residual Memory bundle code publicData privateData dummy execution := by
  obtain ⟨fuel,⟨ctx,calibrated,memory,accepted,observed⟩,reference,decoded,prior,reached,work,progress,computed,
    blind | linear | lookup⟩ := failed
  · exact Or.inr (Or.inr (Or.inr ⟨fuel,⟨ctx,calibrated,memory,accepted,observed⟩,reference,decoded,prior,reached,work,progress,
      computed,Or.inl blind⟩))
  · subst calibrated
    rcases ConstructedGoldPbsLinearSplit.linear_split dummy ctx memory execution.2
        (privateProgram code publicData execution.1 privateData fuel) observed prior reached work progress computed linear with
      bad | ⟨slot,opened,error⟩ | hazard | other
    · exact Or.inl ⟨fuel,bad⟩
    · exact Or.inr (Or.inl ⟨fuel,⟨ctx,rfl,memory,accepted,observed⟩,prior,reached,work,progress,computed,slot,opened,error⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨fuel,Or.inl hazard⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨fuel,other_charged Memory ctx.bundle dummy _ execution.2 other⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨fuel,⟨ctx,calibrated,memory,accepted,observed⟩,reference,decoded,prior,reached,work,progress,
      computed,Or.inr lookup⟩))

/-- Every wrong-output execution under the honest setup is the machine-history
hash event, a single-opening case outside it (extraction, product, known
input or linear check), an equality-point case of the extraction, a charged
event, an equality-point event of the product ZeroCheck, a wrong batch claim
of an NTT link, a row-point event of an NTT link, or residual. -/
theorem cases (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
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
      BatchCase Memory bundle code publicData privateData dummy execution ∨
      RowCase bundle code publicData privateData dummy execution ∨
      Residual Memory bundle code publicData privateData dummy execution := by
  classical
  rcases ConstructedGoldPbsInputWork.cases Memory bundle code publicData privateData dummy execution failed with
    hash | ⟨opening | product | input,safe⟩ | algebraic | ⟨fuel,charged⟩ | equality | batch | row | residual
  · exact Or.inl hash
  · exact Or.inr (Or.inl ⟨Or.inl opening,safe⟩)
  · exact Or.inr (Or.inl ⟨Or.inr (Or.inl product),safe⟩)
  · exact Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inl input)),safe⟩)
  · exact Or.inr (Or.inr (Or.inl algebraic))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨fuel,Or.inr charged⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl equality))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl batch)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl row))))))
  · rcases residual_cases Memory bundle code publicData privateData dummy execution residual with hash | linear | charged | final
    · exact Or.inl hash
    · by_cases root : ∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution
      · exact Or.inl root
      · exact Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inr linear)),root⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl charged)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr final))))))

/-- Outside the shared hash event, the extraction, product, known-input and
linear opening cases are charged together, once, to expected specified work. -/
theorem joint_bound (coins : Measure Tape) (Memory : Type) (bundle : Bundle) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution | (OpeningCase Memory bundle code publicData privateData dummy execution ∨
        ProductCase Memory bundle code publicData privateData dummy execution ∨
        InputCase Memory bundle code publicData privateData dummy execution ∨
        LinearCase Memory bundle code publicData privateData dummy execution) ∧
      ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * OriginalHelperJointProbability.rate := by
  have included : {execution | (OpeningCase Memory bundle code publicData privateData dummy execution ∨
        ProductCase Memory bundle code publicData privateData dummy execution ∨
        InputCase Memory bundle code publicData privateData dummy execution ∨
        LinearCase Memory bundle code publicData privateData dummy execution) ∧
      ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} ⊆
      {execution | OriginalHelperAnyProfile.Failure Memory code publicData privateData dummy (target bundle)
          (NativeBrakedownCalibration.radius .goldilocks (ConstructedGoldArithmeticCalibration.role .finalCoefficients)) execution ∧
        ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} :=
    fun execution failed => ⟨failed.1.elim
      (ConstructedGoldPbsOpeningWork.openingCase_failure Memory bundle code publicData privateData dummy execution)
      (fun rest => rest.elim
        (ConstructedGoldPbsProductOpeningWork.productCase_failure Memory bundle code publicData privateData dummy execution)
        (fun last => last.elim
          (ConstructedGoldPbsInputOpening.inputCase_failure Memory bundle code publicData privateData dummy execution)
          (ConstructedGoldPbsLinearOpening.linearCase_failure Memory bundle code publicData privateData dummy execution))),
      failed.2⟩
  exact (measure_mono included).trans
    (OriginalHelperAnyProfile.joint_bound Memory coins code publicData privateData dummy (target bundle)
      (ConstructedGoldPbsOpeningWork.targetOrigin bundle)
      (ConstructedGoldArithmeticCalibration.role .finalCoefficients) (ConstructedGoldPbsOpeningWork.target_matches bundle)
      (ConstructedGoldPbsOpeningWork.target_width bundle))

/-- The events of `ConstructedGoldPbsInputWork.Charged` and the common-query
hazard of the radix linear check are jointly charged to expected specified
work, with one charge for the non-root reference events. -/
theorem charged_bound (coins : Measure Tape) (Memory : Type) (bundle : Bundle) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution : Tape × World |
        ∃ fuel, Charged Memory bundle dummy (privateProgram code publicData execution.1 privateData fuel) execution.2} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * linearRate +
        (PrivateCoinByteWork.expectedWork coins code publicData privateData * inputRate +
          (PrivateCoinByteWork.expectedWork coins code publicData privateData * compressionRate +
            PrivateCoinByteWork.expectedWork coins code publicData privateData * (ConstructedGoldPbsTailWork.rate + productRate))) := by
  apply CompletedFirstReadKernel.lifetime_bound (Charged Memory bundle dummy) (charged_continued Memory bundle dummy) coins code
    publicData privateData
  intro fuel
  have split : {execution : Tape × World |
        Charged Memory bundle dummy (privateProgram code publicData execution.1 privateData fuel) execution.2} =
      {execution : Tape × World | ∃ position, ConstructedGoldPbsLinearKernel.Hazard
        (privateProgram code publicData execution.1 privateData fuel) bundle Memory dummy position execution.2} ∪
      ({execution : Tape × World | ∃ position, NativeGoldKeySwitchInputKernel.Hazard
          (privateProgram code publicData execution.1 privateData fuel) Memory (read bundle dummy) 9 position execution.2} ∪
        ({execution : Tape × World | ∃ position, NativeGoldNttCompressionKernel.Hazard
            (privateProgram code publicData execution.1 privateData fuel) (read bundle dummy) 8 4
            NativeGoldNttCompressionKernel.productionRoundRate position execution.2} ∪
          {execution : Tape × World | ConstructedGoldPbsProductWork.Charged bundle dummy
            (privateProgram code publicData execution.1 privateData fuel) execution.2})) := by
    ext execution
    rfl
  rw [split]
  exact (measure_union_le _ _).trans (add_le_add
    (ConstructedGoldPbsLinearKernel.prefix_bound Memory bundle dummy coins code publicData privateData fuel)
    ((measure_union_le _ _).trans (add_le_add
      (NativeGoldKeySwitchInputKernel.prefix_bound Memory (read bundle dummy) 9 coins code publicData privateData fuel)
      ((measure_union_le _ _).trans (add_le_add
        (NativeGoldNttCompressionKernel.prefix_bound (read bundle dummy) 8 4 NativeGoldNttCompressionKernel.productionRoundRate
          coins code publicData privateData fuel)
        (ConstructedGoldPbsNttWork.product_prefix coins bundle code publicData privateData dummy fuel))))))

/-- Partial union bound under the honest setup: the terms of
`ConstructedGoldPbsInputWork.wrongOutput_bound` plus `(7/q)^4` per unit of work
for the common-query points of the radix linear check. No bound is claimed for the residual. -/
theorem wrongOutput_bound (coins : Measure Tape) (Memory : Type) (bundle : Bundle)
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution | WrongOutput Memory bundle code publicData privateData execution} ≤
      (ConstructedGoldPbsAlgebraicWork.rate + ConstructedGoldPbsTailWork.rate) *
          PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (productRate + 1/(2 : ENNReal)^240) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        ((compressionRate + NativeGoldNttRowKernel.rate 1 4) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
          (coins.prod law) {execution | BatchCase Memory bundle code publicData privateData dummy execution} +
          (inputRate * PrivateCoinByteWork.expectedWork coins code publicData privateData +
            (linearRate * PrivateCoinByteWork.expectedWork coins code publicData privateData +
              (coins.prod law) {execution | Residual Memory bundle code publicData privateData dummy execution}))) := by
  have cover : {execution | WrongOutput Memory bundle code publicData privateData execution} ⊆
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
                ({execution | BatchCase Memory bundle code publicData privateData dummy execution} ∪
                  ({execution | RowCase bundle code publicData privateData dummy execution} ∪
                    {execution | Residual Memory bundle code publicData privateData dummy execution})))))) :=
    fun execution failed => cases Memory bundle code publicData privateData dummy execution failed
  apply (measure_mono cover).trans
  apply (measure_union_le _ _).trans
  apply (add_le_add (PrivateCoinSharedHash.lifetime_bound coins code publicData privateData dummy)
    ((measure_union_le _ _).trans (add_le_add
      (joint_bound coins Memory bundle code publicData privateData dummy)
      ((measure_union_le _ _).trans (add_le_add
        (ConstructedGoldPbsAlgebraicWork.algebraicCase_bound coins Memory bundle decodeTables code publicData privateData dummy)
        ((measure_union_le _ _).trans (add_le_add
          (charged_bound coins Memory bundle code publicData privateData dummy)
          ((measure_union_le _ _).trans (add_le_add
            (ConstructedGoldPbsProductEqualityWork.equalityCase_bound coins Memory bundle code publicData privateData dummy)
            ((measure_union_le _ _).trans (add_le_add le_rfl
              ((measure_union_le _ _).trans (add_le_add
                (NativeGoldNttRowKernel.lifetime_bound (read bundle dummy) 10 1 4 coins code publicData privateData dummy)
                le_rfl))))))))))))).trans
  exact le_of_eq (by
    simp only [ConstructedGoldPbsAlgebraicWork.rate,ConstructedGoldPbsOpeningWork.rate,ConstructedGoldPbsResidualWork.rate]
    ring)

/-- The same statement at the `2^128` scale: the terms of
`ConstructedGoldPbsInputWork.wrongOutput_work_128` plus `expectedWork/2^112`
for the common-query points of the radix linear check. -/
theorem wrongOutput_work_128 (coins : Measure Tape) (Memory : Type) (bundle : Bundle)
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (2 : ENNReal)^128 * (coins.prod law) {execution | WrongOutput Memory bundle code publicData privateData execution} ≤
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
        (2 : ENNReal)^128 * (coins.prod law)
          {execution | Residual Memory bundle code publicData privateData dummy execution} := by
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
  calc
    _ ≤ (2 : ENNReal)^128 * ((ConstructedGoldPbsAlgebraicWork.rate + ConstructedGoldPbsTailWork.rate) *
          PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (productRate + 1/(2 : ENNReal)^240) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        ((compressionRate + NativeGoldNttRowKernel.rate 1 4) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
          (coins.prod law) {execution | BatchCase Memory bundle code publicData privateData dummy execution} +
          (inputRate * PrivateCoinByteWork.expectedWork coins code publicData privateData +
            (linearRate * PrivateCoinByteWork.expectedWork coins code publicData privateData +
              (coins.prod law) {execution | Residual Memory bundle code publicData privateData dummy execution})))) :=
      mul_le_mul' le_rfl (wrongOutput_bound coins Memory bundle code publicData privateData dummy)
    _ = ((2 : ENNReal)^128 * ConstructedGoldPbsOpeningWork.rate) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        ((2 : ENNReal)^128 * (1/(2 : ENNReal)^240)) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (2 : ENNReal)^128 * (ConstructedGoldPbsTailWork.rate * PrivateCoinByteWork.expectedWork coins code publicData privateData) +
        (2 : ENNReal)^128 * ((productRate + 1/(2 : ENNReal)^240) *
          PrivateCoinByteWork.expectedWork coins code publicData privateData) +
        ((2 : ENNReal)^128 * ((compressionRate + NativeGoldNttRowKernel.rate 1 4) *
            PrivateCoinByteWork.expectedWork coins code publicData privateData) +
          (2 : ENNReal)^128 * (coins.prod law) {execution | BatchCase Memory bundle code publicData privateData dummy execution}) +
        (2 : ENNReal)^128 * (inputRate * PrivateCoinByteWork.expectedWork coins code publicData privateData) +
        (2 : ENNReal)^128 * (linearRate * PrivateCoinByteWork.expectedWork coins code publicData privateData) +
        (2 : ENNReal)^128 * (coins.prod law) {execution | Residual Memory bundle code publicData privateData dummy execution} := by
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
        (2 : ENNReal)^128 * (coins.prod law) {execution | Residual Memory bundle code publicData privateData dummy execution} :=
      add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul' first le_rfl)
        (le_of_eq (by rw [scale 240 112 rfl]))) tail) product) (add_le_add links
          (ConstructedGoldPbsNttOpenings.batchCase_bound coins Memory bundle code publicData privateData dummy))) input) linear) le_rfl
    _ = _ := by
      simp only [div_eq_mul_inv]
      ring

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsRadixWork
