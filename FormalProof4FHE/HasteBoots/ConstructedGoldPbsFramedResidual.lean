module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsResidualWork
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionZeroFrames
@[expose] public section

/-! The wrong-output bound of `ConstructedGoldPbsResidualWork` with the
single-opening framing case removed: framing of the final opening is a
deterministic consequence of acceptance of the standard entry
(`ConstructedGoldClassicalExtractionZeroFrames.standard_single`).

Claimed: `Residual ⊆ Residual'` and the same partial union bound with the
two-case `Residual'`. Not claimed: any bound for `Residual'` (wrong claimed
accumulator, and the increment, ZeroCheck and opening events of the source
frozen in the machine history). `decoding` remains a free parameter. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsFramedResidual
open ConstructedGoldPbsExperiment (Run Decoding WrongOutput publicFields claimedOutput)
open ConstructedGoldPbsStageSplit (BlindResidual)
open ConstructedGoldPbsAmbientSplit (ViewResidual)
open ConstructedGoldPbsResidualWork (rate Residual)
open ClassicalGoldRoleBundle (Bundle)
open ConstructedGoldClassicalStandardEntry (program original)
open ConstructedGoldClassicalKeySwitchEntry (Prefix)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open OracleProgram (run)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction)
open InterpreterScalarLifetime (privateProgram)
open MeasureTheory
noncomputable section

/-- Everything not yet bounded: a wrong-output witness at a horizon with a
wrong claimed accumulator, or an increment, ZeroCheck or opening event of the
source frozen in the machine history. -/
def Residual' (Memory : Type) (bundle : Bundle) (decoding : Decoding) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ witness : Run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ reference, decoding (publicFields witness.ctx) reference ∧ claimedOutput witness.ctx.statement ≠ reference.output ∧
      ∃ (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
        (computed : (run (program witness.ctx witness.memory) execution.2).run.1 =
          .verification prior (.verification reached (.verification work (.done progress)))),
        BlindResidual witness.ctx reference ∨
          ViewResidual dummy witness.ctx witness.memory execution.2
            (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2
            prior reached work progress computed reference

/-- The framing case of `Residual` never occurs. -/
theorem residual_subset (Memory : Type) (bundle : Bundle) (decoding : Decoding) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : Residual Memory bundle decoding code publicData privateData dummy execution) :
    Residual' Memory bundle decoding code publicData privateData dummy execution := by
  obtain ⟨fuel,witness,reference,decoded,wrong,prior,reached,work,progress,computed,blind | unframed | view⟩ := failed
  · exact ⟨fuel,witness,reference,decoded,wrong,prior,reached,work,progress,computed,Or.inl blind⟩
  · exact (unframed (ConstructedGoldClassicalExtractionZeroFrames.standard_single witness.ctx witness.memory execution.2
      prior reached work progress computed)).elim
  · exact ⟨fuel,witness,reference,decoded,wrong,prior,reached,work,progress,computed,Or.inr view⟩

/-- The two residuals are the same event. -/
theorem residual_iff (Memory : Type) (bundle : Bundle) (decoding : Decoding) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World) :
    Residual Memory bundle decoding code publicData privateData dummy execution ↔
      Residual' Memory bundle decoding code publicData privateData dummy execution := by
  refine ⟨residual_subset Memory bundle decoding code publicData privateData dummy execution,?_⟩
  rintro ⟨fuel,witness,reference,decoded,wrong,prior,reached,work,progress,computed,blind | view⟩
  · exact ⟨fuel,witness,reference,decoded,wrong,prior,reached,work,progress,computed,Or.inl blind⟩
  · exact ⟨fuel,witness,reference,decoded,wrong,prior,reached,work,progress,computed,Or.inr (Or.inr view)⟩

/-- Partial union bound: the hash term is charged to expected specified work;
no bound is claimed for the residual term. -/
theorem wrongOutput_bound' (coins : Measure Tape) (Memory : Type) (bundle : Bundle) (decoding : Decoding) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution | WrongOutput Memory bundle decoding code publicData privateData execution} ≤
      rate * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (coins.prod law) {execution | Residual' Memory bundle decoding code publicData privateData dummy execution} :=
  (ConstructedGoldPbsResidualWork.wrongOutput_bound coins Memory bundle decoding code publicData privateData dummy).trans
    (add_le_add le_rfl (measure_mono
      (fun execution failed => residual_subset Memory bundle decoding code publicData privateData dummy execution failed)))

/-- The same statement at the `2^128` scale of the neighbouring work theorems. -/
theorem wrongOutput_work_128' (coins : Measure Tape) (Memory : Type) (bundle : Bundle) (decoding : Decoding)
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (2 : ENNReal)^128 * (coins.prod law) {execution | WrongOutput Memory bundle decoding code publicData privateData execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^31 +
        (2 : ENNReal)^128 * (coins.prod law) {execution | Residual' Memory bundle decoding code publicData privateData dummy execution} :=
  (ConstructedGoldPbsResidualWork.wrongOutput_work_128 coins Memory bundle decoding code publicData privateData dummy).trans
    (add_le_add le_rfl (mul_le_mul' le_rfl (measure_mono
      (fun execution failed => residual_subset Memory bundle decoding code publicData privateData dummy execution failed))))

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsFramedResidual
