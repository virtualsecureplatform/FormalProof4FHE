module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsInputSplit
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsRadixResidual
@[expose] public section

/-! Wrong-output bound of the calibrated native Goldilocks PBS verifier under
the honest-setup decoding, with the known-input link of the final key switch
charged to specified work.

Starting from `ConstructedGoldPbsNttWork.Residual`, the canonical-digit split
`ConstructedGoldPbsRadixSplit.split` gives `WrongInput`, `WrongReconstruction`
or `WrongLookup`, and `ConstructedGoldPbsInputSplit.input_split` removes
`WrongInput`.

Charges added here, per unit of expected specified work:
* opening error of the known-input single opening: no new term; it is a
  failure of the single-opening family already charged for the extraction
  and the 27 product openings (`ConstructedGoldPbsInputOpening.joint_bound`,
  same parameter object, same rate);
* known-input compression points: `(7/q)^4 ≤ 1/2^244`
  (`NativeGoldKeySwitchInputKernel`). Its receipt events are the non-root
  reference events already charged (`Charged`).

Claimed: the pointwise split `residual_cases`, `cases`, the joint bound
`charged_bound`, and the two wrong-output bounds with the smaller `Residual`.
Not claimed: any bound for `Residual` (wrong claimed accumulator; a failed
radix linear relation or a failed comparison lookup on the machine-history
candidate tables); binding of the bootstrapping-key roots. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsInputWork
open ConstructedGoldPbsRadixSplit (WrongReconstruction WrongLookup)
open ConstructedGoldPbsInputOpening (InputCase)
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

/-- Rate of the known-input compression hazard: `(7/q)^4`. -/
def inputRate : ENNReal := NativeGoldKeySwitchInputKernel.rate

/-- A known-input compression hazard at some position, or the charged event
of the NTT links and the two ZeroChecks. The non-root reference event appears once. -/
def Charged (Memory : Type) (bundle : Bundle) (dummy : Digest) (machine : Program State) (world : World) : Prop :=
  (∃ position, NativeGoldKeySwitchInputKernel.Hazard machine Memory (read bundle dummy) 9 position world) ∨
    ConstructedGoldPbsNttWork.Charged bundle dummy machine world

theorem charged_continued (Memory : Type) (bundle : Bundle) (dummy : Digest) (machine : Program State)
    (next : State → Program State) (world : World) (occurred : Charged Memory bundle dummy machine world) :
    Charged Memory bundle dummy (bind machine next) world := by
  by_cases other : GlobalReferenceBad.OtherBad (bind machine next) world
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr other)))))
  rcases occurred with ⟨position,hazard⟩ | links
  · exact Or.inl ⟨position,NativeGoldKeySwitchInputKernel.hazard_continued next hazard
      (fun coverage => other (Or.inr (Or.inr (Or.inl coverage))))
      (fun collision => other (Or.inr (Or.inr (Or.inr collision))))⟩
  · exact Or.inr (ConstructedGoldPbsNttWork.charged_continued bundle dummy machine next world links)

/-- Everything not yet bounded: a wrong-output witness under the honest setup
with a wrong claimed accumulator, a failed radix linear relation or a failed
comparison lookup on the candidate tables of the machine history. -/
def Residual (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ witness : Run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ reference, Decoded witness.ctx execution.2
        (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2 reference ∧
      ∃ (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
        (_ : (run (program witness.ctx witness.memory) execution.2).run.1 =
          .verification prior (.verification reached (.verification work (.done progress)))),
        BlindResidual witness.ctx reference ∨
          WrongReconstruction bundle dummy execution.2
            (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2
            (nativeContext (original witness.ctx) prior).front.input.proof.input
            (nativeContext (original witness.ctx) prior).front.input.proof.coefficients.val
            (nativeContext (original witness.ctx) prior).front.input.proof.decomposition.borrowRoots.val ∨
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

/-- The residual of the NTT layer is the machine-history hash event, an
opening error of the known-input opening, a charged event, or the residual
without the known-input link. -/
theorem residual_cases (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : ConstructedGoldPbsNttWork.Residual Memory bundle code publicData privateData dummy execution) :
    (∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution) ∨
      InputCase Memory bundle code publicData privateData dummy execution ∨
      (∃ fuel, Charged Memory bundle dummy (privateProgram code publicData execution.1 privateData fuel) execution.2) ∨
      Residual Memory bundle code publicData privateData dummy execution := by
  obtain ⟨fuel,⟨ctx,calibrated,memory,accepted,observed⟩,reference,decoded,prior,reached,work,progress,computed,blind | digits⟩ := failed
  · exact Or.inr (Or.inr (Or.inr ⟨fuel,⟨ctx,calibrated,memory,accepted,observed⟩,reference,decoded,prior,reached,work,progress,
      computed,Or.inl blind⟩))
  · subst calibrated
    rcases ConstructedGoldPbsRadixSplit.split ctx.bundle dummy execution.2 _
        (nativeContext (original ctx) prior).front.input.proof.input _
        (nativeContext (original ctx) prior).front.input.proof.decomposition.borrowRoots.val _ digits with input | linear | lookup
    · rcases ConstructedGoldPbsInputSplit.input_split dummy ctx memory execution.2
          (privateProgram code publicData execution.1 privateData fuel) observed prior reached work progress computed input with
        bad | ⟨known,error⟩ | hazard | coverage | collision
      · exact Or.inl ⟨fuel,bad⟩
      · exact Or.inr (Or.inl ⟨fuel,⟨ctx,rfl,memory,accepted,observed⟩,prior,reached,work,progress,computed,known,error⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨fuel,Or.inl hazard⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨fuel,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl coverage))))))))⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨fuel,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr collision))))))))⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨fuel,⟨ctx,rfl,memory,accepted,observed⟩,reference,decoded,prior,reached,work,progress,
        computed,Or.inr (Or.inl linear)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨fuel,⟨ctx,rfl,memory,accepted,observed⟩,reference,decoded,prior,reached,work,progress,
        computed,Or.inr (Or.inr lookup)⟩))

/-- Every wrong-output execution under the honest setup is the machine-history
hash event, a single-opening case outside it (extraction, product or known
input), an equality-point case of the extraction, a charged event, an
equality-point event of the product ZeroCheck, a wrong batch claim of an NTT
link, a row-point event of an NTT link, or residual. -/
theorem cases (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : WrongOutput Memory bundle code publicData privateData execution) :
    (∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution) ∨
      ((OpeningCase Memory bundle code publicData privateData dummy execution ∨
          ProductCase Memory bundle code publicData privateData dummy execution ∨
          InputCase Memory bundle code publicData privateData dummy execution) ∧
        ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution) ∨
      AlgebraicCase Memory bundle decodeTables code publicData privateData dummy execution ∨
      (∃ fuel, Charged Memory bundle dummy (privateProgram code publicData execution.1 privateData fuel) execution.2) ∨
      Case Memory bundle code publicData privateData dummy (EqualityEvent Memory dummy) execution ∨
      BatchCase Memory bundle code publicData privateData dummy execution ∨
      RowCase bundle code publicData privateData dummy execution ∨
      Residual Memory bundle code publicData privateData dummy execution := by
  classical
  rcases ConstructedGoldPbsNttWork.cases Memory bundle code publicData privateData dummy execution failed with
    hash | ⟨opening | product,safe⟩ | algebraic | ⟨fuel,charged⟩ | equality | batch | row | residual
  · exact Or.inl hash
  · exact Or.inr (Or.inl ⟨Or.inl opening,safe⟩)
  · exact Or.inr (Or.inl ⟨Or.inr (Or.inl product),safe⟩)
  · exact Or.inr (Or.inr (Or.inl algebraic))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨fuel,Or.inr charged⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl equality))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl batch)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl row))))))
  · rcases residual_cases Memory bundle code publicData privateData dummy execution residual with hash | input | charged | final
    · exact Or.inl hash
    · by_cases root : ∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution
      · exact Or.inl root
      · exact Or.inr (Or.inl ⟨Or.inr (Or.inr input),root⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl charged)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr final))))))

/-- The ZeroCheck events, the compression hazards of the NTT links and the
known-input compression hazard are jointly charged to expected specified
work, with one charge for the non-root reference events. -/
theorem charged_bound (coins : Measure Tape) (Memory : Type) (bundle : Bundle) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution : Tape × World |
        ∃ fuel, Charged Memory bundle dummy (privateProgram code publicData execution.1 privateData fuel) execution.2} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * inputRate +
        (PrivateCoinByteWork.expectedWork coins code publicData privateData * compressionRate +
          PrivateCoinByteWork.expectedWork coins code publicData privateData * (ConstructedGoldPbsTailWork.rate + productRate)) := by
  apply CompletedFirstReadKernel.lifetime_bound (Charged Memory bundle dummy) (charged_continued Memory bundle dummy) coins code
    publicData privateData
  intro fuel
  have split : {execution : Tape × World |
        Charged Memory bundle dummy (privateProgram code publicData execution.1 privateData fuel) execution.2} =
      {execution : Tape × World | ∃ position, NativeGoldKeySwitchInputKernel.Hazard
        (privateProgram code publicData execution.1 privateData fuel) Memory (read bundle dummy) 9 position execution.2} ∪
      ({execution : Tape × World | ∃ position, NativeGoldNttCompressionKernel.Hazard
          (privateProgram code publicData execution.1 privateData fuel) (read bundle dummy) 8 4
          NativeGoldNttCompressionKernel.productionRoundRate position execution.2} ∪
        {execution : Tape × World | ConstructedGoldPbsProductWork.Charged bundle dummy
          (privateProgram code publicData execution.1 privateData fuel) execution.2}) := by
    ext execution
    rfl
  rw [split]
  exact (measure_union_le _ _).trans (add_le_add
    (NativeGoldKeySwitchInputKernel.prefix_bound Memory (read bundle dummy) 9 coins code publicData privateData fuel)
    ((measure_union_le _ _).trans (add_le_add
      (NativeGoldNttCompressionKernel.prefix_bound (read bundle dummy) 8 4 NativeGoldNttCompressionKernel.productionRoundRate
        coins code publicData privateData fuel)
      (ConstructedGoldPbsNttWork.product_prefix coins bundle code publicData privateData dummy fuel))))

/-- Partial union bound under the honest setup: the terms of
`ConstructedGoldPbsNttWork.wrongOutput_bound` plus `(7/q)^4` per unit of work
for the known-input compression points. No bound is claimed for the residual. -/
theorem wrongOutput_bound (coins : Measure Tape) (Memory : Type) (bundle : Bundle)
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution | WrongOutput Memory bundle code publicData privateData execution} ≤
      (ConstructedGoldPbsAlgebraicWork.rate + ConstructedGoldPbsTailWork.rate) *
          PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (productRate + 1/(2 : ENNReal)^240) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        ((compressionRate + NativeGoldNttRowKernel.rate 1 4) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
          (coins.prod law) {execution | BatchCase Memory bundle code publicData privateData dummy execution} +
          (inputRate * PrivateCoinByteWork.expectedWork coins code publicData privateData +
            (coins.prod law) {execution | Residual Memory bundle code publicData privateData dummy execution})) := by
  have cover : {execution | WrongOutput Memory bundle code publicData privateData execution} ⊆
      {execution | ∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} ∪
        ({execution | (OpeningCase Memory bundle code publicData privateData dummy execution ∨
              ProductCase Memory bundle code publicData privateData dummy execution ∨
              InputCase Memory bundle code publicData privateData dummy execution) ∧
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
      (ConstructedGoldPbsInputOpening.joint_bound coins Memory bundle code publicData privateData dummy)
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
`ConstructedGoldPbsNttWork.wrongOutput_work_128` plus `expectedWork/2^116`
for the known-input compression points. -/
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
  calc
    _ ≤ (2 : ENNReal)^128 * ((ConstructedGoldPbsAlgebraicWork.rate + ConstructedGoldPbsTailWork.rate) *
          PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (productRate + 1/(2 : ENNReal)^240) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        ((compressionRate + NativeGoldNttRowKernel.rate 1 4) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
          (coins.prod law) {execution | BatchCase Memory bundle code publicData privateData dummy execution} +
          (inputRate * PrivateCoinByteWork.expectedWork coins code publicData privateData +
            (coins.prod law) {execution | Residual Memory bundle code publicData privateData dummy execution}))) :=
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
        (2 : ENNReal)^128 * (coins.prod law) {execution | Residual Memory bundle code publicData privateData dummy execution} :=
      add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul' first le_rfl)
        (le_of_eq (by rw [scale 240 112 rfl]))) tail) product) (add_le_add links
          (ConstructedGoldPbsNttOpenings.batchCase_bound coins Memory bundle code publicData privateData dummy))) input) le_rfl
    _ = _ := by
      simp only [div_eq_mul_inv]
      ring

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsInputWork
