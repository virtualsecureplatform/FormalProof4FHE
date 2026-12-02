module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsTailWork
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsIncrementSplit
@[expose] public section

/-! The wrong-output bound of `ConstructedGoldPbsTailWork` with the increment
event replaced by the cases of `ConstructedGoldPbsIncrementSplit.split`, at
the same horizon, run, reference and source view.

Claimed: `ConstructedGoldPbsTailWork.Residual ⊆ Residual` and the same two
bounds with the same charged rates. Not claimed: any bound for `Residual`.
Its hash case is the machine-history event `NativeRootFamilyLifetime.Bad`
already charged in the rate through `PrivateCoinSharedHash`; it is kept as a
case here, not charged a second time and not removed. The unframed and
table-root cases are deterministic and not discharged. `decoding` remains a
free parameter and does not mention the history, so it cannot by itself
exclude `WrongKeyRows`. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsIncrementResidual
open ConstructedGoldPbsExperiment (Run Decoding WrongOutput publicFields claimedOutput)
open ConstructedGoldPbsStageSplit (BlindResidual)
open ConstructedGoldPbsAmbientSplit (View)
open ConstructedGoldPbsIncrementSplit (Unframed nttRoot Factors Links)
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
wrong claimed accumulator, the hash event of the machine history, an unframed
factor opening, a non-primitive NTT table root, or, for source views of the
final coefficient source and of all key-product factors in the machine
history, one of the four links of the increment chain. -/
def Residual (Memory : Type) (bundle : Bundle) (decoding : Decoding)
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest)
    (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ witness : Run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ reference, decoding (publicFields witness.ctx) reference ∧ claimedOutput witness.ctx.statement ≠ reference.output ∧
      ∃ (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
        (computed : (run (program witness.ctx witness.memory) execution.2).run.1 =
          .verification prior (.verification reached (.verification work (.done progress)))),
        BlindResidual witness.ctx reference ∨
          NativeRootFamilyLifetime.Bad dummy (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2 ∨
          Unframed reached ∨
          ¬IsPrimitiveRoot (nttRoot witness.ctx.runtime.tables) (2^(10+1)) ∨
          ∃ (prepared : Prepared)
            (view : View dummy (original witness.ctx) execution.2 prior reached work prepared
              (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2),
            SourceHistoryOwnerLog.selected (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2
              view.context work.terminal.source.root = view.log ∧
            ∃ factors : Factors dummy (original witness.ctx) execution.2 prior reached
                (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2,
              Links dummy witness.ctx witness.memory execution.2 prior reached work progress computed view reference factors

/-- The earlier residual is contained in the split residual. -/
theorem residual_subset (Memory : Type) (bundle : Bundle) (decoding : Decoding) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : ConstructedGoldPbsTailWork.Residual Memory bundle decoding code publicData privateData dummy execution) :
    Residual Memory bundle decoding code publicData privateData dummy execution := by
  obtain ⟨fuel,witness,reference,decoded,wrong,prior,reached,work,progress,computed,blind | ⟨prepared,view,selected,increment⟩⟩ := failed
  · exact ⟨fuel,witness,reference,decoded,wrong,prior,reached,work,progress,computed,Or.inl blind⟩
  · refine ⟨fuel,witness,reference,decoded,wrong,prior,reached,work,progress,computed,Or.inr ?_⟩
    rcases ConstructedGoldPbsIncrementSplit.split dummy witness.ctx witness.memory execution.2 _
        ((OracleProgram.run_replay (privateProgram code publicData execution.1 privateData fuel)).truthful execution.2)
        witness.observed prior reached work progress computed view reference increment with bad | unframed | root | ⟨factors,links⟩
    · exact Or.inl bad
    · exact Or.inr (Or.inl unframed)
    · exact Or.inr (Or.inr (Or.inl root))
    · exact Or.inr (Or.inr (Or.inr ⟨prepared,view,selected,factors,links⟩))

/-- Partial union bound with the rates of `ConstructedGoldPbsTailWork.wrongOutput_bound`
and the split residual; no bound is claimed for the residual. -/
theorem wrongOutput_bound (coins : Measure Tape) (Memory : Type) (bundle : Bundle) (decoding : Decoding)
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution | WrongOutput Memory bundle decoding code publicData privateData execution} ≤
      (ConstructedGoldPbsAlgebraicWork.rate + ConstructedGoldPbsTailWork.rate) *
          PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (coins.prod law) {execution | Residual Memory bundle decoding code publicData privateData dummy execution} :=
  (ConstructedGoldPbsTailWork.wrongOutput_bound coins Memory bundle decoding code publicData privateData dummy).trans
    (add_le_add le_rfl (measure_mono
      (fun execution failed => residual_subset Memory bundle decoding code publicData privateData dummy execution failed)))

/-- The same statement at the `2^128` scale. -/
theorem wrongOutput_work_128 (coins : Measure Tape) (Memory : Type) (bundle : Bundle) (decoding : Decoding)
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (2 : ENNReal)^128 * (coins.prod law) {execution | WrongOutput Memory bundle decoding code publicData privateData execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^8 +
        PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^112 +
        (PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^112 +
          (PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^107 +
            PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^31)) +
        (2 : ENNReal)^128 * (coins.prod law)
          {execution | Residual Memory bundle decoding code publicData privateData dummy execution} :=
  (ConstructedGoldPbsTailWork.wrongOutput_work_128 coins Memory bundle decoding code publicData privateData dummy).trans
    (add_le_add le_rfl (mul_le_mul' le_rfl (measure_mono
      (fun execution failed => residual_subset Memory bundle decoding code publicData privateData dummy execution failed))))

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsIncrementResidual
