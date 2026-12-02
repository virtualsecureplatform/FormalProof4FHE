module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsNttSplit
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductWork
@[expose] public section

/-! Wrong-output bound of the calibrated native Goldilocks PBS verifier under
the honest-setup decoding, with the fourteen folded NTT links of the final
key switch charged to specified work.

The event `WrongOutput` and its hypothesis `Decoded` are those of
`ConstructedGoldPbsSetupResidual`. Starting from
`ConstructedGoldPbsProductWork.Residual`, the split
`ConstructedGoldPbsNttSplit.increment_split` removes `WrongTransform` (link
13) and replaces `WrongDigits` by `WrongCoefficientDigits` (links 0..12).

Charges added here, per unit of expected specified work:
* batch openings of all links, both sides, all transcript profiles: one
  failure of the registered final-coefficient target,
  `2^128 * Pr ≤ (9/4096) * work` (`ConstructedGoldPbsNttOpenings.batchCase_bound`);
* row points: `(1/q)^4 ≤ 1/2^255` (`NativeGoldNttRowKernel`, one row variable, four points);
* compression: `64*(7/q)^4 ≤ 1/2^238` (`NativeGoldNttCompressionKernel`,
  eight rounds, four lanes, both sides). Its receipt events are the non-root
  reference events already charged with the ZeroCheck events (`Charged`), so
  no new reference term appears.

Claimed: the pointwise split `residual_cases`, `cases`, the joint bound
`charged_bound`, and the two wrong-output bounds with the smaller `Residual`.
Not claimed: any bound for `Residual` (wrong claimed accumulator, or a
coefficient digit source that is not the canonical digit of the negated mask);
binding of the bootstrapping-key roots. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsNttWork
open ConstructedGoldPbsExperiment (Run)
open ConstructedGoldPbsSetupResidual (Decoded WrongOutput)
open ConstructedGoldPbsStageSplit (BlindResidual)
open ConstructedGoldPbsNttSplit (read WrongCoefficientDigits)
open ConstructedGoldPbsNttOpenings (BatchCase)
open ConstructedGoldPbsProductEqualityWork (EqualityEvent ZeroEvent Case)
open ConstructedGoldPbsProductCandidates (candidates candidates_size)
open ConstructedGoldPbsOpeningWork (OpeningCase)
open ConstructedGoldPbsProductOpeningWork (ProductCase)
open ConstructedGoldPbsAlgebraicWork (AlgebraicCase)
open ConstructedGoldPbsHidingWork (HidingCase)
open ConstructedGoldPbsTailWork (TailCase)
open ConstructedGoldPbsProductWork (productRate productRate_le)
open NativeGoldKeySwitchTableDecoder (decodeTables)
open ClassicalGoldRoleBundle (Bundle)
open ConstructedGoldClassicalStandardEntry (Context program original)
open ConstructedGoldClassicalKeySwitchEntry (Prefix nativeContext)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (Input World law)
open OracleProgram (Program bind run)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction State)
open InterpreterScalarLifetime (privateProgram)
open MeasureTheory
noncomputable section

/-- At some horizon the machine program has a row-point event of the NTT link family. -/
def RowCase (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World) : Prop :=
  ∃ fuel, FirstReadVectorKernel.Event (NativeGoldNttRowKernel.family (read bundle dummy) 10 1 4)
    (privateProgram code publicData execution.1 privateData fuel) execution.2

/-- Rate of the compression hazard: `64*(7/q)^4`. -/
def compressionRate : ENNReal := NativeGoldNttCompressionKernel.rate 8 4 NativeGoldNttCompressionKernel.productionRoundRate

/-- A compression hazard of an NTT link at some position, or the charged
event of the two ZeroChecks. The non-root reference event appears once. -/
def Charged (bundle : Bundle) (dummy : Digest) (machine : Program State) (world : World) : Prop :=
  (∃ position, NativeGoldNttCompressionKernel.Hazard machine (read bundle dummy) 8 4
      NativeGoldNttCompressionKernel.productionRoundRate position world) ∨
    ConstructedGoldPbsProductWork.Charged bundle dummy machine world

theorem charged_continued (bundle : Bundle) (dummy : Digest) (machine : Program State) (next : State → Program State)
    (world : World) (occurred : Charged bundle dummy machine world) : Charged bundle dummy (bind machine next) world := by
  by_cases other : GlobalReferenceBad.OtherBad (bind machine next) world
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr other))))
  rcases occurred with ⟨position,hazard⟩ | product
  · exact Or.inl ⟨position,NativeGoldNttCompressionKernel.hazard_continued next hazard
      (fun coverage => other (Or.inr (Or.inr (Or.inl coverage))))
      (fun collision => other (Or.inr (Or.inr (Or.inr collision))))⟩
  · exact Or.inr (ConstructedGoldPbsProductWork.charged_continued bundle dummy machine next world product)

/-- Everything not yet bounded: a wrong-output witness under the honest setup
with a wrong claimed accumulator, or with a coefficient digit source of the
final key switch whose candidate table in the machine history is not the
canonical digit of the negated claimed mask. -/
def Residual (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ witness : Run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ reference, Decoded witness.ctx execution.2
        (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2 reference ∧
      ∃ (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
        (_ : (run (program witness.ctx witness.memory) execution.2).run.1 =
          .verification prior (.verification reached (.verification work (.done progress)))),
        BlindResidual witness.ctx reference ∨
          WrongCoefficientDigits bundle dummy execution.2
            (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2
            (nativeContext (original witness.ctx) prior).front.input.proof.coefficients.val
            (ConstructedGoldPbsExperiment.claimedAccumulator witness.ctx false)

/-- The residual is a sub-event of the wrong-output event. -/
theorem residual_wrong (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : Residual Memory bundle code publicData privateData dummy execution) :
    WrongOutput Memory bundle code publicData privateData execution := by
  obtain ⟨fuel,witness,reference,decoded,_⟩ := failed
  exact ⟨fuel,witness,reference,decoded⟩

/-- The residual of the product layer is a wrong batch claim of an NTT link,
a row-point event, a charged event, or the residual without NTT links. -/
theorem residual_cases (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : ConstructedGoldPbsProductWork.Residual Memory bundle code publicData privateData dummy execution) :
    BatchCase Memory bundle code publicData privateData dummy execution ∨
      RowCase bundle code publicData privateData dummy execution ∨
      (∃ fuel, Charged bundle dummy (privateProgram code publicData execution.1 privateData fuel) execution.2) ∨
      Residual Memory bundle code publicData privateData dummy execution := by
  obtain ⟨fuel,⟨ctx,calibrated,memory,accepted,observed⟩,reference,decoded,prior,reached,work,progress,computed,blind | rest⟩ := failed
  · exact Or.inr (Or.inr (Or.inr ⟨fuel,⟨ctx,calibrated,memory,accepted,observed⟩,reference,decoded,prior,reached,work,progress,
      computed,Or.inl blind⟩))
  · obtain ⟨prepared,view,_,factors,size,wrong⟩ := rest
    subst calibrated
    rcases ConstructedGoldPbsNttSplit.increment_split dummy ctx memory execution.2
        (privateProgram code publicData execution.1 privateData fuel) observed prior reached work progress computed decoded.1
        view factors size (ConstructedGoldPbsExperiment.claimedAccumulator ctx false) wrong with
      ⟨slot,link,receipt,member,batch⟩ | row | (hazard | coverage | collision) | digits
    · exact Or.inl ⟨fuel,⟨ctx,rfl,memory,accepted,observed⟩,prior,reached,work,progress,computed,slot,link,receipt,member,batch⟩
    · exact Or.inr (Or.inl ⟨fuel,row⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨fuel,Or.inl hazard⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨fuel,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl coverage)))))))⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨fuel,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr collision)))))))⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨fuel,⟨ctx,rfl,memory,accepted,observed⟩,reference,decoded,prior,reached,work,progress,
        computed,Or.inr digits⟩))

/-- Every wrong-output execution under the honest setup is the machine-history
hash event, an opening case outside it, an equality-point case of the
extraction, a charged event (ZeroCheck hiding or tail, NTT compression,
non-root reference), an equality-point event of the product ZeroCheck, a wrong
batch claim of an NTT link, a row-point event of an NTT link, or residual. -/
theorem cases (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : WrongOutput Memory bundle code publicData privateData execution) :
    (∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution) ∨
      ((OpeningCase Memory bundle code publicData privateData dummy execution ∨
          ProductCase Memory bundle code publicData privateData dummy execution) ∧
        ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution) ∨
      AlgebraicCase Memory bundle decodeTables code publicData privateData dummy execution ∨
      (∃ fuel, Charged bundle dummy (privateProgram code publicData execution.1 privateData fuel) execution.2) ∨
      Case Memory bundle code publicData privateData dummy (EqualityEvent Memory dummy) execution ∨
      BatchCase Memory bundle code publicData privateData dummy execution ∨
      RowCase bundle code publicData privateData dummy execution ∨
      Residual Memory bundle code publicData privateData dummy execution := by
  rcases ConstructedGoldPbsProductWork.cases Memory bundle code publicData privateData dummy execution failed with
    hash | opening | algebraic | zero | equality | residual
  · exact Or.inl hash
  · exact Or.inr (Or.inl opening)
  · exact Or.inr (Or.inr (Or.inl algebraic))
  · obtain ⟨fuel,charged⟩ := ConstructedGoldPbsProductWork.zero_event Memory bundle code publicData privateData dummy execution zero
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨fuel,Or.inr charged⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl equality))))
  · rcases residual_cases Memory bundle code publicData privateData dummy execution residual with batch | row | charged | final
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl batch)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl row))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl charged)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr final))))))

/-- The charged event of the two ZeroChecks at one instruction horizon. -/
theorem product_prefix (coins : Measure Tape) (bundle : Bundle) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (fuel : ℕ) :
    (coins.prod law) {execution : Tape × World | ConstructedGoldPbsProductWork.Charged bundle dummy
        (privateProgram code publicData execution.1 privateData fuel) execution.2} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * (ConstructedGoldPbsTailWork.rate + productRate) := by
  have split : {execution : Tape × World | ConstructedGoldPbsProductWork.Charged bundle dummy
        (privateProgram code publicData execution.1 privateData fuel) execution.2} =
      {execution : Tape × World | ∃ position, NativeGoldRelationHidingKernel.Hazard
        (privateProgram code publicData execution.1 privateData fuel) (candidates bundle dummy) ConstructedGoldPbsHidingKernel.rate
        position execution.2} ∪
      ({execution : Tape × World | ∃ position, NativeGoldRelationTailKernel.Hazard
          (privateProgram code publicData execution.1 privateData fuel) (candidates bundle dummy) 8
          ConstructedGoldPbsTailKernel.roundRate position execution.2} ∪
        ({execution : Tape × World | ∃ position, ConstructedGoldPbsHidingKernel.Hazard
            (privateProgram code publicData execution.1 privateData fuel) bundle dummy position execution.2} ∪
          {execution : Tape × World | ConstructedGoldPbsTailWork.TailCharged bundle dummy
            (privateProgram code publicData execution.1 privateData fuel) execution.2})) := by
    ext execution
    rfl
  rw [split]
  apply (measure_union_le _ _).trans
  apply (add_le_add
    (CompletedFirstReadKernel.prefix_bound ConstructedGoldPbsHidingKernel.rate
      (fun machine position world => NativeGoldRelationHidingKernel.Hazard machine (candidates bundle dummy)
        ConstructedGoldPbsHidingKernel.rate position world)
      (fun machine position world => NativeGoldRelationHidingKernel.conditional machine (candidates bundle dummy)
        (candidates_size bundle dummy) ConstructedGoldPbsHidingKernel.rate position world)
      coins code publicData privateData fuel)
    ((measure_union_le _ _).trans (add_le_add
      (CompletedFirstReadKernel.prefix_bound (((8 : ℕ) : ENNReal)*ConstructedGoldPbsTailKernel.roundRate)
        (fun machine position world => NativeGoldRelationTailKernel.Hazard machine (candidates bundle dummy) 8
          ConstructedGoldPbsTailKernel.roundRate position world)
        (fun machine position world => NativeGoldRelationTailKernel.conditional machine (candidates bundle dummy)
          (candidates_size bundle dummy) 8 ConstructedGoldPbsTailKernel.roundRate position world)
        coins code publicData privateData fuel)
      ((measure_union_le _ _).trans (add_le_add
        (CompletedFirstReadKernel.prefix_bound ConstructedGoldPbsHidingKernel.rate
          (fun machine position world => ConstructedGoldPbsHidingKernel.Hazard machine bundle dummy position world)
          (fun machine position world => ConstructedGoldPbsHidingKernel.conditional machine bundle dummy position world)
          coins code publicData privateData fuel)
        (ConstructedGoldPbsTailWork.tailCharged_prefix coins bundle code publicData privateData dummy fuel)))))).trans
  exact le_of_eq (by
    simp only [ConstructedGoldPbsTailWork.rate,productRate,ConstructedGoldPbsTailKernel.rate,Nat.cast_ofNat]
    ring)

/-- The ZeroCheck events and the compression hazards of the NTT links are
jointly charged to expected specified work, with one charge for the non-root
reference events. -/
theorem charged_bound (coins : Measure Tape) (bundle : Bundle) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution : Tape × World |
        ∃ fuel, Charged bundle dummy (privateProgram code publicData execution.1 privateData fuel) execution.2} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * compressionRate +
        PrivateCoinByteWork.expectedWork coins code publicData privateData * (ConstructedGoldPbsTailWork.rate + productRate) := by
  apply CompletedFirstReadKernel.lifetime_bound (Charged bundle dummy) (charged_continued bundle dummy) coins code publicData privateData
  intro fuel
  have split : {execution : Tape × World | Charged bundle dummy (privateProgram code publicData execution.1 privateData fuel) execution.2} =
      {execution : Tape × World | ∃ position, NativeGoldNttCompressionKernel.Hazard
        (privateProgram code publicData execution.1 privateData fuel) (read bundle dummy) 8 4
        NativeGoldNttCompressionKernel.productionRoundRate position execution.2} ∪
      {execution : Tape × World | ConstructedGoldPbsProductWork.Charged bundle dummy
        (privateProgram code publicData execution.1 privateData fuel) execution.2} := by
    ext execution
    rfl
  rw [split]
  exact (measure_union_le _ _).trans (add_le_add
    (NativeGoldNttCompressionKernel.prefix_bound (read bundle dummy) 8 4 NativeGoldNttCompressionKernel.productionRoundRate
      coins code publicData privateData fuel)
    (product_prefix coins bundle code publicData privateData dummy fuel))

/-- Partial union bound under the honest setup: the rate of
`ConstructedGoldPbsProductWork.wrongOutput_bound` plus `64*(7/q)^4 + (1/q)^4`
for the compression and row-point events of the NTT links, plus the
probability of a wrong batch claim. No bound is claimed for the residual. -/
theorem wrongOutput_bound (coins : Measure Tape) (Memory : Type) (bundle : Bundle)
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution | WrongOutput Memory bundle code publicData privateData execution} ≤
      (ConstructedGoldPbsAlgebraicWork.rate + ConstructedGoldPbsTailWork.rate) *
          PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (productRate + 1/(2 : ENNReal)^240) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        ((compressionRate + NativeGoldNttRowKernel.rate 1 4) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
          (coins.prod law) {execution | BatchCase Memory bundle code publicData privateData dummy execution} +
          (coins.prod law) {execution | Residual Memory bundle code publicData privateData dummy execution}) := by
  have cover : {execution | WrongOutput Memory bundle code publicData privateData execution} ⊆
      {execution | ∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} ∪
        ({execution | (OpeningCase Memory bundle code publicData privateData dummy execution ∨
              ProductCase Memory bundle code publicData privateData dummy execution) ∧
            ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} ∪
          ({execution | AlgebraicCase Memory bundle decodeTables code publicData privateData dummy execution} ∪
            ({execution : Tape × World |
                ∃ fuel, Charged bundle dummy (privateProgram code publicData execution.1 privateData fuel) execution.2} ∪
              ({execution | Case Memory bundle code publicData privateData dummy (EqualityEvent Memory dummy) execution} ∪
                ({execution | BatchCase Memory bundle code publicData privateData dummy execution} ∪
                  ({execution | RowCase bundle code publicData privateData dummy execution} ∪
                    {execution | Residual Memory bundle code publicData privateData dummy execution})))))) :=
    fun execution failed => cases Memory bundle code publicData privateData dummy execution failed
  apply (measure_mono cover).trans
  apply (measure_union_le _ _).trans
  apply (add_le_add (PrivateCoinSharedHash.lifetime_bound coins code publicData privateData dummy)
    ((measure_union_le _ _).trans (add_le_add
      (ConstructedGoldPbsProductOpeningWork.joint_bound coins Memory bundle code publicData privateData dummy)
      ((measure_union_le _ _).trans (add_le_add
        (ConstructedGoldPbsAlgebraicWork.algebraicCase_bound coins Memory bundle decodeTables code publicData privateData dummy)
        ((measure_union_le _ _).trans (add_le_add
          (charged_bound coins bundle code publicData privateData dummy)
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
`ConstructedGoldPbsProductWork.wrongOutput_work_128`, plus
`expectedWork/2^110` (NTT compression), `expectedWork/2^127` (NTT row points)
and `(9/4096)*expectedWork` (batch openings of the NTT links). -/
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
  calc
    _ ≤ (2 : ENNReal)^128 * ((ConstructedGoldPbsAlgebraicWork.rate + ConstructedGoldPbsTailWork.rate) *
          PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (productRate + 1/(2 : ENNReal)^240) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        ((compressionRate + NativeGoldNttRowKernel.rate 1 4) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
          (coins.prod law) {execution | BatchCase Memory bundle code publicData privateData dummy execution} +
          (coins.prod law) {execution | Residual Memory bundle code publicData privateData dummy execution})) :=
      mul_le_mul' le_rfl (wrongOutput_bound coins Memory bundle code publicData privateData dummy)
    _ = ((2 : ENNReal)^128 * ConstructedGoldPbsOpeningWork.rate) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        ((2 : ENNReal)^128 * (1/(2 : ENNReal)^240)) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (2 : ENNReal)^128 * (ConstructedGoldPbsTailWork.rate * PrivateCoinByteWork.expectedWork coins code publicData privateData) +
        (2 : ENNReal)^128 * ((productRate + 1/(2 : ENNReal)^240) *
          PrivateCoinByteWork.expectedWork coins code publicData privateData) +
        ((2 : ENNReal)^128 * ((compressionRate + NativeGoldNttRowKernel.rate 1 4) *
            PrivateCoinByteWork.expectedWork coins code publicData privateData) +
          (2 : ENNReal)^128 * (coins.prod law) {execution | BatchCase Memory bundle code publicData privateData dummy execution}) +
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
        (2 : ENNReal)^128 * (coins.prod law) {execution | Residual Memory bundle code publicData privateData dummy execution} :=
      add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul' first le_rfl) (le_of_eq (by rw [scale 240 112 rfl]))) tail)
        product) (add_le_add links
          (ConstructedGoldPbsNttOpenings.batchCase_bound coins Memory bundle code publicData privateData dummy))) le_rfl
    _ = _ := by
      simp only [div_eq_mul_inv]
      ring

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsNttWork
