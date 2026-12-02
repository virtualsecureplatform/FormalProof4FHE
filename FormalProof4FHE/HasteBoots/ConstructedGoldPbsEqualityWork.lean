module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsSourceMention
@[expose] public section

/-! The equality-point event of the final extraction ZeroCheck of the
calibrated native Goldilocks PBS verifier is charged in full. With the
concrete decoder `NativeGoldKeySwitchTableDecoder.decodeTables`, the two side
conditions of `ConstructedGoldPbsAlgebraicWork` hold for every accepted
standard-entry run: the coefficient key is mentioned by the extraction parent
and the decoder returns the public tables. The two corresponding disjuncts of
the residual are empty.

Claimed: the partial union bound with the smaller `Residual`. Not claimed: any
bound for `Residual`, which keeps the wrong claimed accumulator, the increment
event, the first-round hiding event and the tail-round root event.
`decoding` remains a free parameter. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsEqualityWork
open ConstructedGoldPbsExperiment (Run Decoding WrongOutput publicFields claimedOutput)
open ConstructedGoldPbsStageSplit (BlindResidual)
open ConstructedGoldPbsAmbientSplit (View IncrementResidual)
open ConstructedGoldPbsAlgebraicExposure (HidingResidual TailResidual)
open ConstructedGoldPbsAlgebraicWork (rate)
open NativeGoldKeySwitchTableDecoder (decodeTables)
open ClassicalGoldRoleBundle (Bundle)
open ConstructedGoldClassicalStandardEntry (program original)
open ConstructedGoldClassicalKeySwitchEntry (Prefix)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeGoldPcsWorkers (Prepared)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open OracleProgram (run)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction)
open InterpreterScalarLifetime (privateProgram)
open MeasureTheory
noncomputable section

/-- Everything not yet bounded: a wrong-output witness at a horizon with a
wrong claimed accumulator, or, for a source view of the machine history, the
increment event, the first-round hiding event or the tail-round root event. -/
def Residual (Memory : Type) (bundle : Bundle) (decoding : Decoding)
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest)
    (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ witness : Run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ reference, decoding (publicFields witness.ctx) reference ∧ claimedOutput witness.ctx.statement ≠ reference.output ∧
      ∃ (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
        (computed : (run (program witness.ctx witness.memory) execution.2).run.1 =
          .verification prior (.verification reached (.verification work (.done progress)))),
        BlindResidual witness.ctx reference ∨
          ∃ (prepared : Prepared)
            (view : View dummy (original witness.ctx) execution.2 prior reached work prepared
              (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2),
            SourceHistoryOwnerLog.selected (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2
              view.context work.terminal.source.root = view.log ∧
            (IncrementResidual dummy witness.ctx witness.memory execution.2 prior reached work progress computed view reference ∨
              HidingResidual dummy witness.ctx witness.memory execution.2 prior reached work progress computed view ∨
              TailResidual dummy witness.ctx witness.memory execution.2 prior reached work progress computed view)

/-- With the concrete decoder the earlier residual is contained in the smaller one. -/
theorem residual_subset (Memory : Type) (bundle : Bundle) (decoding : Decoding) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : ConstructedGoldPbsAlgebraicWork.Residual Memory bundle decoding decodeTables code publicData privateData dummy execution) :
    Residual Memory bundle decoding code publicData privateData dummy execution := by
  obtain ⟨fuel,witness,reference,decoded,wrong,prior,reached,work,progress,computed,blind | ⟨prepared,view,selected,rest⟩⟩ := failed
  · exact ⟨fuel,witness,reference,decoded,wrong,prior,reached,work,progress,computed,Or.inl blind⟩
  · refine ⟨fuel,witness,reference,decoded,wrong,prior,reached,work,progress,computed,Or.inr ⟨prepared,view,selected,?_⟩⟩
    rcases rest with increment | ⟨_,unmentioned⟩ | ⟨_,undecoded⟩ | hidden | tail
    · exact Or.inl increment
    · exact (ConstructedGoldPbsSourceMention.standard dummy witness.ctx witness.memory execution.2 prior reached work progress
        computed view unmentioned).elim
    · exact (ConstructedGoldPbsTableDecoder.standard witness.ctx witness.memory execution.2 prior reached work progress
        computed undecoded).elim
    · exact Or.inr (Or.inl hidden)
    · exact Or.inr (Or.inr tail)

/-- Partial union bound: the hash, opening and equality-point terms are
charged to expected specified work at rate `1/2^159 + (17/2^141 + 1/2^255) + 1/2^240`;
no bound is claimed for the residual. -/
theorem wrongOutput_bound (coins : Measure Tape) (Memory : Type) (bundle : Bundle) (decoding : Decoding)
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution | WrongOutput Memory bundle decoding code publicData privateData execution} ≤
      rate * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (coins.prod law) {execution | Residual Memory bundle decoding code publicData privateData dummy execution} :=
  (ConstructedGoldPbsAlgebraicWork.wrongOutput_bound coins Memory bundle decoding decodeTables code publicData privateData dummy).trans
    (add_le_add le_rfl (measure_mono (fun execution failed =>
      residual_subset Memory bundle decoding code publicData privateData dummy execution failed)))

/-- The same statement at the `2^128` scale of the neighbouring work theorems. -/
theorem wrongOutput_work_128 (coins : Measure Tape) (Memory : Type) (bundle : Bundle) (decoding : Decoding)
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (2 : ENNReal)^128 * (coins.prod law) {execution | WrongOutput Memory bundle decoding code publicData privateData execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^8 +
        PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^112 +
        (2 : ENNReal)^128 * (coins.prod law)
          {execution | Residual Memory bundle decoding code publicData privateData dummy execution} :=
  (ConstructedGoldPbsAlgebraicWork.wrongOutput_work_128 coins Memory bundle decoding decodeTables code publicData privateData dummy).trans
    (add_le_add le_rfl (mul_le_mul' le_rfl (measure_mono (fun execution failed =>
      residual_subset Memory bundle decoding code publicData privateData dummy execution failed))))

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsEqualityWork
