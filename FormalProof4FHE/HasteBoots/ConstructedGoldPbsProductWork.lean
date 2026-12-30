module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductEqualityWork
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductZeroExposure
@[expose] public section

/-! Wrong-output bound of the calibrated native Goldilocks PBS verifier under
the honest-setup decoding, with the three ZeroCheck events of the key-product
relation of the final key switch charged to specified work.

The event `WrongOutput` and its hypothesis `Decoded` are those of
`ConstructedGoldPbsSetupResidual`. The equality-point event is charged by
`ConstructedGoldPbsProductEqualityWork.equalityCase_bound`. The
first-reduction hiding event and the tail-round root event of the product
ZeroCheck are hazards of the relation kernels for the instance
`ConstructedGoldPbsProductCandidates.candidates`, unless the machine program
has a non-root reference event `GlobalReferenceBad.OtherBad`; that event is
the one already charged with the hiding and tail events of the final
extraction, and is charged once for both ZeroChecks (`Charged`, `zero_bound`).

Rates per unit of expected specified work added here: `8*(8/q)^4 ≤ 1/2^240`
(equality points, one candidate per stream), `(15/q)^4 ≤ 1/2^240` (first
reduction, four lanes, degree 14) and `8*(21/q)^4 ≤ 1/2^235` (eight tail
rounds, four lanes, round degree at most 21). No new hash or reference term.

Claimed: the pointwise case split `cases`, the joint bound `zero_bound`, and
the two wrong-output bounds with the smaller `Residual`. Not claimed: any
bound for `Residual` (wrong claimed accumulator, `WrongDigits`,
`WrongTransform`); binding of the bootstrapping-key roots. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductWork
open ConstructedGoldPbsExperiment (Run)
open ConstructedGoldPbsSetupResidual (Decoded WrongOutput)
open ConstructedGoldPbsStageSplit (BlindResidual)
open ConstructedGoldPbsAmbientSplit (View candidate)
open ConstructedGoldPbsIncrementSplit (Factors nttRoot WrongDigits WrongTransform)
open ConstructedGoldPbsProductEqualityWork (FactorEvent EqualityEvent HidingEvent TailEvent ZeroEvent Case)
open ConstructedGoldPbsProductCandidates (candidates candidates_size)
open ConstructedGoldPbsOpeningWork (OpeningCase)
open ConstructedGoldPbsProductOpeningWork (ProductCase)
open ConstructedGoldPbsAlgebraicWork (AlgebraicCase)
open ConstructedGoldPbsHidingWork (HidingCase)
open ConstructedGoldPbsTailWork (TailCase)
open ConstructedGoldClassicalExtractionSourceOutput (radius)
open NativeGoldKeySwitchTableDecoder (decodeTables)
open ClassicalGoldRoleBundle (Bundle)
open ConstructedGoldClassicalStandardEntry (Context program original)
open ConstructedGoldClassicalKeySwitchEntry (Prefix)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeGoldPcsWorkers (Prepared)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (Input World law)
open OracleProgram (Program bind run)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction State)
open InterpreterScalarLifetime (privateProgram)
open MeasureTheory
noncomputable section

/-- A hiding or tail hazard of the product ZeroCheck at some position, or the
charged event of the extraction ZeroCheck (its hiding or tail hazard, or a
non-root reference event). The reference event appears once. -/
def Charged (bundle : Bundle) (dummy : Digest) (machine : Program State) (world : World) : Prop :=
  (∃ position, NativeGoldRelationHidingKernel.Hazard machine (candidates bundle dummy) ConstructedGoldPbsHidingKernel.rate
      position world) ∨
    (∃ position, NativeGoldRelationTailKernel.Hazard machine (candidates bundle dummy) 8 ConstructedGoldPbsTailKernel.roundRate
      position world) ∨
    ConstructedGoldPbsTailWork.Charged bundle dummy machine world

theorem charged_continued (bundle : Bundle) (dummy : Digest) (machine : Program State) (next : State → Program State)
    (world : World) (occurred : Charged bundle dummy machine world) : Charged bundle dummy (bind machine next) world := by
  by_cases other : GlobalReferenceBad.OtherBad (bind machine next) world
  · exact Or.inr (Or.inr (Or.inr (Or.inr other)))
  rcases occurred with ⟨position,member,⟨witness⟩⟩ | ⟨position,member,round,⟨witness⟩⟩ | extraction
  · exact Or.inl ⟨position,member,NativeGoldRelationHidingKernel.continued witness next
      (fun coverage => other (Or.inr (Or.inr (Or.inl coverage))))
      (fun collision => other (Or.inr (Or.inr (Or.inr collision))))⟩
  · exact Or.inr (Or.inl ⟨position,member,round,NativeGoldRelationTailKernel.continued witness next
      (fun coverage => other (Or.inr (Or.inr (Or.inl coverage))))
      (fun collision => other (Or.inr (Or.inr (Or.inr collision))))⟩)
  · exact Or.inr (Or.inr (ConstructedGoldPbsTailWork.charged_continued bundle dummy machine next world extraction))

/-- The hiding or tail case of the extraction, or the hiding or tail event of
the product ZeroCheck, is a charged event of the machine at the same horizon. -/
theorem zero_event (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : (HidingCase Memory bundle code publicData privateData dummy execution ∨
        TailCase Memory bundle code publicData privateData dummy execution) ∨
      Case Memory bundle code publicData privateData dummy (ZeroEvent Memory dummy) execution) :
    ∃ fuel, Charged bundle dummy (privateProgram code publicData execution.1 privateData fuel) execution.2 := by
  rcases failed with extraction | product
  · obtain ⟨fuel,charged⟩ := ConstructedGoldPbsTailWork.zeroCase_event Memory bundle code publicData privateData dummy execution
      extraction
    exact ⟨fuel,Or.inr (Or.inr charged)⟩
  · obtain ⟨fuel,⟨ctx,calibrated,memory,_,observed⟩,prior,reached,work,progress,computed,factors,hidden | tail⟩ := product
    · subst calibrated
      obtain ⟨info,admitted,draw,first,initial,points,facts,count,widths,hidden⟩ := hidden
      rcases ConstructedGoldPbsProductZeroExposure.hiding_event (ctx := original ctx) memory _ observed work progress computed
          (ConstructedGoldPbsIncrementSplit.standard_digits ctx memory execution.2 prior reached work progress computed) factors
          info admitted draw first initial points facts count widths hidden with hazard | other
      · exact ⟨fuel,Or.inl hazard⟩
      · exact ⟨fuel,Or.inr (Or.inr (Or.inr (Or.inr other)))⟩
    · subst calibrated
      obtain ⟨info,admitted,draw,first,initial,points,facts,tail⟩ := tail
      rcases ConstructedGoldPbsProductZeroExposure.tail_event (ctx := original ctx) memory _ observed work progress computed
          (ConstructedGoldPbsIncrementSplit.standard_digits ctx memory execution.2 prior reached work progress computed) factors
          info admitted draw first initial points facts tail with hazard | other
      · exact ⟨fuel,Or.inr (Or.inl hazard)⟩
      · exact ⟨fuel,Or.inr (Or.inr (Or.inr (Or.inr other)))⟩

/-- Rate of the hiding and tail events of the product ZeroCheck:
`(15/q)^4 + 8*(21/q)^4`. -/
def productRate : ENNReal := ConstructedGoldPbsHidingKernel.rate + ConstructedGoldPbsTailKernel.rate

theorem productRate_le : productRate ≤ 1/(2 : ENNReal)^240 + 1/(2 : ENNReal)^235 :=
  add_le_add ConstructedGoldPbsHidingKernel.rate_le ConstructedGoldPbsTailKernel.rate_le

/-- The hiding and tail events of the extraction ZeroCheck and of the product
ZeroCheck are jointly charged to expected specified work, with one charge for
the non-root reference events. -/
theorem zero_bound (coins : Measure Tape) (Memory : Type) (bundle : Bundle) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution | (HidingCase Memory bundle code publicData privateData dummy execution ∨
        TailCase Memory bundle code publicData privateData dummy execution) ∨
      Case Memory bundle code publicData privateData dummy (ZeroEvent Memory dummy) execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * (ConstructedGoldPbsTailWork.rate + productRate) := by
  apply (measure_mono (t := {e : Tape × World | ∃ fuel, Charged bundle dummy
    (privateProgram code publicData e.1 privateData fuel) e.2}) (fun execution failed =>
    zero_event Memory bundle code publicData privateData dummy execution failed)).trans
  apply CompletedFirstReadKernel.lifetime_bound (Charged bundle dummy) (charged_continued bundle dummy) coins code publicData privateData
  intro fuel
  have split : {execution : Tape × World | Charged bundle dummy (privateProgram code publicData execution.1 privateData fuel) execution.2} =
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

/-- Everything not yet bounded: a wrong-output witness under the honest setup
with a wrong claimed accumulator, or, for source views of the final
coefficient source and of all key-product factors in the machine history, a
wrong digit source or a wrong result transform. -/
def Residual (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ witness : Run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ reference, Decoded witness.ctx execution.2
        (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2 reference ∧
      ∃ (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
        (computed : (run (program witness.ctx witness.memory) execution.2).run.1 =
          .verification prior (.verification reached (.verification work (.done progress)))),
        BlindResidual witness.ctx reference ∨
          ∃ (prepared : Prepared)
            (view : View dummy (original witness.ctx) execution.2 prior reached work prepared
              (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2),
            SourceHistoryOwnerLog.selected (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2
              view.context work.terminal.source.root = view.log ∧
            ∃ factors : Factors dummy (original witness.ctx) execution.2 prior reached
                (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2,
              ∃ size : 2^work.claim.query.length*
                  ((ConstructedGoldClassicalExtractionObligations.nativeContext (original witness.ctx) prior reached).input.parameters 0).width.val = 2*1024,
                WrongDigits (nttRoot witness.ctx.runtime.tables) (ConstructedGoldPbsExperiment.claimedAccumulator witness.ctx false) factors ∨
                  WrongTransform (nttRoot witness.ctx.runtime.tables) factors
                    (NativeGoldExtractionCandidateCipher.increment
                      (ConstructedGoldClassicalExtractionObligations.nativeContext (original witness.ctx) prior reached) work size
                      (candidate dummy (original witness.ctx) witness.memory execution.2 prior reached work progress computed view radius))

/-- The residual is a sub-event of the wrong-output event. -/
theorem residual_wrong (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : Residual Memory bundle code publicData privateData dummy execution) :
    WrongOutput Memory bundle code publicData privateData execution := by
  obtain ⟨fuel,witness,reference,decoded,_⟩ := failed
  exact ⟨fuel,witness,reference,decoded⟩

/-- The residual of the equality layer is a hiding or tail event of the
product ZeroCheck or the residual without product events. -/
theorem residual_cases (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : ConstructedGoldPbsProductEqualityWork.Residual Memory bundle code publicData privateData dummy
      (ZeroEvent Memory dummy) execution) :
    Case Memory bundle code publicData privateData dummy (ZeroEvent Memory dummy) execution ∨
      Residual Memory bundle code publicData privateData dummy execution := by
  rcases ConstructedGoldPbsProductEqualityWork.residual_split Memory bundle code publicData privateData dummy
      (ZeroEvent Memory dummy) (ZeroEvent Memory dummy) (fun _ _ _ _ _ _ => False)
      (fun _ _ _ _ _ _ occurred => Or.inl occurred) execution failed with zero | rest
  · exact Or.inl zero
  · obtain ⟨fuel,witness,reference,decoded,prior,reached,work,progress,computed,blind | rest⟩ := rest
    · exact Or.inr ⟨fuel,witness,reference,decoded,prior,reached,work,progress,computed,Or.inl blind⟩
    · obtain ⟨prepared,view,selected,factors,size,digits | impossible | transform⟩ := rest
      · exact Or.inr ⟨fuel,witness,reference,decoded,prior,reached,work,progress,computed,
          Or.inr ⟨prepared,view,selected,factors,size,Or.inl digits⟩⟩
      · exact impossible.elim
      · exact Or.inr ⟨fuel,witness,reference,decoded,prior,reached,work,progress,computed,
          Or.inr ⟨prepared,view,selected,factors,size,Or.inr transform⟩⟩

/-- Every wrong-output execution under the honest setup is the machine-history
hash event, an opening case of the extraction or of a product factor outside
it, an equality-point case of the extraction, a hiding or tail event of the
extraction or of the product ZeroCheck, an equality-point event of the
product ZeroCheck, or residual. -/
theorem cases (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : WrongOutput Memory bundle code publicData privateData execution) :
    (∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution) ∨
      ((OpeningCase Memory bundle code publicData privateData dummy execution ∨
          ProductCase Memory bundle code publicData privateData dummy execution) ∧
        ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution) ∨
      AlgebraicCase Memory bundle decodeTables code publicData privateData dummy execution ∨
      ((HidingCase Memory bundle code publicData privateData dummy execution ∨
          TailCase Memory bundle code publicData privateData dummy execution) ∨
        Case Memory bundle code publicData privateData dummy (ZeroEvent Memory dummy) execution) ∨
      Case Memory bundle code publicData privateData dummy (EqualityEvent Memory dummy) execution ∨
      Residual Memory bundle code publicData privateData dummy execution := by
  rcases ConstructedGoldPbsProductResidual.cases Memory bundle code publicData privateData dummy execution failed with
    hash | opening | algebraic | hidden | residual
  · exact Or.inl hash
  · exact Or.inr (Or.inl opening)
  · exact Or.inr (Or.inr (Or.inl algebraic))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hidden))))
  · rcases ConstructedGoldPbsProductEqualityWork.residual_cases Memory bundle code publicData privateData dummy execution residual with
      equality | rest
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl equality))))
    · rcases residual_cases Memory bundle code publicData privateData dummy execution rest with zero | final
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr zero))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr final))))

/-- Partial union bound under the honest setup: the rate of
`ConstructedGoldPbsProductResidual.wrongOutput_bound` plus
`(15/q)^4 + 8*(21/q)^4 + 1/2^240` for the three ZeroCheck events of the
key-product relation. No bound is claimed for the residual. -/
theorem wrongOutput_bound (coins : Measure Tape) (Memory : Type) (bundle : Bundle)
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution | WrongOutput Memory bundle code publicData privateData execution} ≤
      (ConstructedGoldPbsAlgebraicWork.rate + ConstructedGoldPbsTailWork.rate) *
          PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (productRate + 1/(2 : ENNReal)^240) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (coins.prod law) {execution | Residual Memory bundle code publicData privateData dummy execution} := by
  have cover : {execution | WrongOutput Memory bundle code publicData privateData execution} ⊆
      {execution | ∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} ∪
        ({execution | (OpeningCase Memory bundle code publicData privateData dummy execution ∨
              ProductCase Memory bundle code publicData privateData dummy execution) ∧
            ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} ∪
          ({execution | AlgebraicCase Memory bundle decodeTables code publicData privateData dummy execution} ∪
            ({execution | (HidingCase Memory bundle code publicData privateData dummy execution ∨
                  TailCase Memory bundle code publicData privateData dummy execution) ∨
                Case Memory bundle code publicData privateData dummy (ZeroEvent Memory dummy) execution} ∪
              ({execution | Case Memory bundle code publicData privateData dummy (EqualityEvent Memory dummy) execution} ∪
                {execution | Residual Memory bundle code publicData privateData dummy execution})))) :=
    fun execution failed => cases Memory bundle code publicData privateData dummy execution failed
  apply (measure_mono cover).trans
  apply (measure_union_le _ _).trans
  apply (add_le_add (PrivateCoinSharedHash.lifetime_bound coins code publicData privateData dummy)
    ((measure_union_le _ _).trans (add_le_add
      (ConstructedGoldPbsProductOpeningWork.joint_bound coins Memory bundle code publicData privateData dummy)
      ((measure_union_le _ _).trans (add_le_add
        (ConstructedGoldPbsAlgebraicWork.algebraicCase_bound coins Memory bundle decodeTables code publicData privateData dummy)
        ((measure_union_le _ _).trans (add_le_add
          (zero_bound coins Memory bundle code publicData privateData dummy)
          ((measure_union_le _ _).trans (add_le_add
            (ConstructedGoldPbsProductEqualityWork.equalityCase_bound coins Memory bundle code publicData privateData dummy)
            le_rfl))))))))).trans
  exact le_of_eq (by
    simp only [ConstructedGoldPbsAlgebraicWork.rate,ConstructedGoldPbsOpeningWork.rate,ConstructedGoldPbsResidualWork.rate]
    ring)

/-- The same statement at the `2^128` scale: the terms of
`ConstructedGoldPbsProductResidual.wrongOutput_work_128`, plus
`expectedWork/2^112` (equality points), `expectedWork/2^112` (first-reduction
hiding) and `expectedWork/2^107` (tail rounds) for the product ZeroCheck. -/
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
  calc
    _ ≤ (2 : ENNReal)^128 * ((ConstructedGoldPbsAlgebraicWork.rate + ConstructedGoldPbsTailWork.rate) *
          PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (productRate + 1/(2 : ENNReal)^240) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (coins.prod law) {execution | Residual Memory bundle code publicData privateData dummy execution}) :=
      mul_le_mul' le_rfl (wrongOutput_bound coins Memory bundle code publicData privateData dummy)
    _ = ((2 : ENNReal)^128 * ConstructedGoldPbsOpeningWork.rate) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        ((2 : ENNReal)^128 * (1/(2 : ENNReal)^240)) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (2 : ENNReal)^128 * (ConstructedGoldPbsTailWork.rate * PrivateCoinByteWork.expectedWork coins code publicData privateData) +
        (2 : ENNReal)^128 * ((productRate + 1/(2 : ENNReal)^240) *
          PrivateCoinByteWork.expectedWork coins code publicData privateData) +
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
        (2 : ENNReal)^128 * (coins.prod law) {execution | Residual Memory bundle code publicData privateData dummy execution} :=
      add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul' first le_rfl) (le_of_eq (by rw [scale 240 112 rfl]))) tail)
        product) le_rfl
    _ = _ := by
      simp only [div_eq_mul_inv]
      ring

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductWork
