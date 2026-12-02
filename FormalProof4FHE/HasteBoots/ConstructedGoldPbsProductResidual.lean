module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsFramedProductResidual
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductOpeningWork
@[expose] public section

/-! Wrong-output bound of the calibrated native Goldilocks PBS verifier under
the honest-setup decoding, with `WrongProduct` replaced by the three ZeroCheck
events of the key-product relation.

The event `WrongOutput`, its hypothesis `Decoded` and all rates are those of
`ConstructedGoldPbsFramedProductResidual`. By
`ConstructedGoldPbsProductExposure.standard`, `WrongProduct` is an opening
error of one of the 27 factor openings or `Algebraic` (equality-point miss,
first-reduction hiding or tail-round root event of the product ZeroCheck for
the factor tables frozen in the machine history). The opening errors are
charged together with the extraction opening, once, by
`ConstructedGoldPbsProductOpeningWork.joint_bound`.

Claimed: the pointwise case split `cases` and the two bounds with unchanged
rates and the smaller `Residual`. Not claimed: any bound for `Residual`
(wrong claimed accumulator, `WrongDigits`, `WrongTransform`, and the three
ZeroCheck events `Algebraic` of the product relation, which are not charged
here); binding of the bootstrapping-key roots. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductResidual
open ConstructedGoldPbsExperiment (Run)
open ConstructedGoldPbsSetupResidual (Decoded WrongOutput)
open ConstructedGoldPbsStageSplit (BlindResidual)
open ConstructedGoldPbsAmbientSplit (View candidate)
open ConstructedGoldPbsIncrementSplit (Factors nttRoot WrongDigits WrongTransform)
open ConstructedGoldPbsProductExposure (Algebraic)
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
open OracleProgram (run)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction)
open InterpreterScalarLifetime (privateProgram)
open MeasureTheory
noncomputable section

/-- The links of the increment chain that remain: a wrong digit source, an
event of the product ZeroCheck for the frozen factor tables, or a wrong
result transform. -/
def Links {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory)
    (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    {prepared : Prepared} {history : List Observation}
    (view : View dummy (original ctx) world prior reached work prepared history)
    (factors : Factors dummy (original ctx) world prior reached history) : Prop :=
  ∃ size : 2^work.claim.query.length*
      ((ConstructedGoldClassicalExtractionObligations.nativeContext (original ctx) prior reached).input.parameters 0).width.val = 2*1024,
    WrongDigits (nttRoot ctx.runtime.tables) (ConstructedGoldPbsExperiment.claimedAccumulator ctx false) factors ∨
      Algebraic factors ∨
      WrongTransform (nttRoot ctx.runtime.tables) factors
        (NativeGoldExtractionCandidateCipher.increment
          (ConstructedGoldClassicalExtractionObligations.nativeContext (original ctx) prior reached) work size
          (candidate dummy (original ctx) memory world prior reached work progress computed view radius))

/-- Everything not yet bounded: a wrong-output witness under the honest setup
with a wrong claimed accumulator, or, for source views of the final
coefficient source and of all key-product factors in the machine history, a
wrong digit source, an event of the product ZeroCheck or a wrong result
transform. -/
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
              Links dummy witness.ctx witness.memory execution.2 prior reached work progress computed view factors

/-- The residual is a sub-event of the wrong-output event. -/
theorem residual_wrong (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : Residual Memory bundle code publicData privateData dummy execution) :
    WrongOutput Memory bundle code publicData privateData execution := by
  obtain ⟨fuel,witness,reference,decoded,_⟩ := failed
  exact ⟨fuel,witness,reference,decoded⟩

/-- Every wrong-output execution under the honest setup is the machine-history
hash event, an opening case of the extraction or of a product factor outside
it, an equality-point case, a hiding or tail case, or residual. -/
theorem cases (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : WrongOutput Memory bundle code publicData privateData execution) :
    (∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution) ∨
      ((OpeningCase Memory bundle code publicData privateData dummy execution ∨
          ProductCase Memory bundle code publicData privateData dummy execution) ∧
        ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution) ∨
      AlgebraicCase Memory bundle decodeTables code publicData privateData dummy execution ∨
      (HidingCase Memory bundle code publicData privateData dummy execution ∨
        TailCase Memory bundle code publicData privateData dummy execution) ∨
      Residual Memory bundle code publicData privateData dummy execution := by
  rcases ConstructedGoldPbsFramedProductResidual.cases Memory bundle code publicData privateData dummy execution failed with
    hash | opening | algebraic | hidden | residual
  · exact Or.inl hash
  · exact Or.inr (Or.inl ⟨Or.inl opening.1,opening.2⟩)
  · exact Or.inr (Or.inr (Or.inl algebraic))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hidden)))
  · obtain ⟨fuel,witness,reference,decoded,prior,reached,work,progress,computed,blind | rest⟩ := residual
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨fuel,witness,reference,decoded,prior,reached,work,progress,computed,Or.inl blind⟩)))
    · obtain ⟨prepared,view,selected,factors,size,digits | product | transform⟩ := rest
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨fuel,witness,reference,decoded,prior,reached,work,progress,computed,
          Or.inr ⟨prepared,view,selected,factors,size,Or.inl digits⟩⟩)))
      · rcases ConstructedGoldPbsProductExposure.standard witness.ctx witness.memory execution.2 prior reached work progress
            computed factors product with ⟨slot,error⟩ | zero
        · by_cases root : ∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution
          · exact Or.inl root
          · exact Or.inr (Or.inl ⟨Or.inr ⟨fuel,witness,prior,reached,work,progress,computed,slot.val,factors slot,error⟩,root⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨fuel,witness,reference,decoded,prior,reached,work,progress,computed,
            Or.inr ⟨prepared,view,selected,factors,size,Or.inr (Or.inl zero)⟩⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨fuel,witness,reference,decoded,prior,reached,work,progress,computed,
          Or.inr ⟨prepared,view,selected,factors,size,Or.inr (Or.inr transform)⟩⟩)))

/-- Partial union bound under the honest setup, with the charged rate of
`ConstructedGoldPbsSetupResidual.wrongOutput_bound`; the 27 factor openings
share the single-opening charge of the extraction opening. No bound is
claimed for the residual. -/
theorem wrongOutput_bound (coins : Measure Tape) (Memory : Type) (bundle : Bundle)
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution | WrongOutput Memory bundle code publicData privateData execution} ≤
      (ConstructedGoldPbsAlgebraicWork.rate + ConstructedGoldPbsTailWork.rate) *
          PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (coins.prod law) {execution | Residual Memory bundle code publicData privateData dummy execution} := by
  have cover : {execution | WrongOutput Memory bundle code publicData privateData execution} ⊆
      {execution | ∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} ∪
        ({execution | (OpeningCase Memory bundle code publicData privateData dummy execution ∨
              ProductCase Memory bundle code publicData privateData dummy execution) ∧
            ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} ∪
          ({execution | AlgebraicCase Memory bundle decodeTables code publicData privateData dummy execution} ∪
            ({execution | HidingCase Memory bundle code publicData privateData dummy execution ∨
                TailCase Memory bundle code publicData privateData dummy execution} ∪
              {execution | Residual Memory bundle code publicData privateData dummy execution}))) :=
    fun execution failed => cases Memory bundle code publicData privateData dummy execution failed
  apply (measure_mono cover).trans
  apply (measure_union_le _ _).trans
  apply (add_le_add (PrivateCoinSharedHash.lifetime_bound coins code publicData privateData dummy)
    ((measure_union_le _ _).trans (add_le_add
      (ConstructedGoldPbsProductOpeningWork.joint_bound coins Memory bundle code publicData privateData dummy)
      ((measure_union_le _ _).trans (add_le_add
        (ConstructedGoldPbsAlgebraicWork.algebraicCase_bound coins Memory bundle decodeTables code publicData privateData dummy)
        ((measure_union_le _ _).trans (add_le_add
          (ConstructedGoldPbsTailWork.zeroCase_bound coins Memory bundle code publicData privateData dummy) le_rfl))))))).trans
  exact le_of_eq (by
    simp only [ConstructedGoldPbsAlgebraicWork.rate,ConstructedGoldPbsOpeningWork.rate,ConstructedGoldPbsResidualWork.rate]
    ring)

/-- The same statement at the `2^128` scale, with the terms of
`ConstructedGoldPbsSetupResidual.wrongOutput_work_128`. -/
theorem wrongOutput_work_128 (coins : Measure Tape) (Memory : Type) (bundle : Bundle)
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (2 : ENNReal)^128 * (coins.prod law) {execution | WrongOutput Memory bundle code publicData privateData execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^8 +
        PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^112 +
        (PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^112 +
          (PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^107 +
            PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^31)) +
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
  calc
    _ ≤ (2 : ENNReal)^128 * ((ConstructedGoldPbsAlgebraicWork.rate + ConstructedGoldPbsTailWork.rate) *
          PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (coins.prod law) {execution | Residual Memory bundle code publicData privateData dummy execution}) :=
      mul_le_mul' le_rfl (wrongOutput_bound coins Memory bundle code publicData privateData dummy)
    _ = ((2 : ENNReal)^128 * ConstructedGoldPbsOpeningWork.rate) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        ((2 : ENNReal)^128 * (1/(2 : ENNReal)^240)) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (2 : ENNReal)^128 * (ConstructedGoldPbsTailWork.rate * PrivateCoinByteWork.expectedWork coins code publicData privateData) +
        (2 : ENNReal)^128 * (coins.prod law) {execution | Residual Memory bundle code publicData privateData dummy execution} := by
      simp only [ConstructedGoldPbsAlgebraicWork.rate]
      ring
    _ ≤ (2^8 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (2^112 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        ((2^112 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData +
          ((2^107 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData +
            (2^31 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData)) +
        (2 : ENNReal)^128 * (coins.prod law) {execution | Residual Memory bundle code publicData privateData dummy execution} :=
      add_le_add (add_le_add (add_le_add (mul_le_mul' first le_rfl) (le_of_eq (by rw [scale 240 112 rfl]))) tail) le_rfl
    _ = _ := by
      simp only [div_eq_mul_inv]
      ring

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductResidual
