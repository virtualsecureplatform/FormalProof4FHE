module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsRadixSplit
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsNttWork
@[expose] public section

/-! Wrong-output bound of the calibrated native Goldilocks PBS verifier under
the honest-setup decoding, with the residual of
`ConstructedGoldPbsNttWork` split by the canonical-digit identity of the
final key-switch radix stage.

`Residual` holds, for one accepted run in the machine history, a wrong claimed
accumulator (`BlindResidual`), or one of the three events of
`ConstructedGoldPbsRadixSplit` on the machine-history candidate tables of the
sources committed by the proof: the known-input root `proof.input`, the
coefficient roots `proof.coefficients` and the borrow roots
`proof.decomposition.borrowRoots`, all read under the final-coefficient
parameter object.

Claimed: `residual_cases` (pointwise inclusion of the earlier residual) and
`wrongOutput_work_128` with the rates of
`ConstructedGoldPbsNttWork.wrongOutput_work_128` unchanged.
Not claimed: any bound for `Residual`; that the three radix events are
excluded by an accepted run (the known-input opening, the linear check and the
comparison lookups are not used here). -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsRadixResidual
open ConstructedGoldPbsRadixSplit (WrongInput WrongReconstruction WrongLookup)
open ConstructedGoldPbsExperiment (Run)
open ConstructedGoldPbsSetupResidual (Decoded WrongOutput)
open ConstructedGoldPbsStageSplit (BlindResidual)
open ClassicalGoldRoleBundle (Bundle)
open ConstructedGoldClassicalStandardEntry (program original)
open ConstructedGoldClassicalKeySwitchEntry (Prefix nativeContext)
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

/-- Everything not yet bounded: a wrong-output witness under the honest setup
with a wrong claimed accumulator, a wrong known-input candidate table, a
failed radix linear relation or a failed comparison lookup on the candidate
tables of the machine history. -/
def Residual (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ witness : Run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ reference, Decoded witness.ctx execution.2
        (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2 reference ∧
      ∃ (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
        (_ : (run (program witness.ctx witness.memory) execution.2).run.1 =
          .verification prior (.verification reached (.verification work (.done progress)))),
        BlindResidual witness.ctx reference ∨
          WrongInput bundle dummy execution.2
            (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2
            (nativeContext (original witness.ctx) prior).front.input.proof.input
            (ConstructedGoldPbsExperiment.claimedAccumulator witness.ctx false) ∨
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

/-- The residual of the NTT layer is contained in the residual of this module. -/
theorem residual_cases (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : ConstructedGoldPbsNttWork.Residual Memory bundle code publicData privateData dummy execution) :
    Residual Memory bundle code publicData privateData dummy execution := by
  obtain ⟨fuel,witness,reference,decoded,prior,reached,work,progress,computed,blind | digits⟩ := failed
  · exact ⟨fuel,witness,reference,decoded,prior,reached,work,progress,computed,Or.inl blind⟩
  · exact ⟨fuel,witness,reference,decoded,prior,reached,work,progress,computed,
      Or.inr (ConstructedGoldPbsRadixSplit.split bundle dummy execution.2 _ _ _ _ _ digits)⟩

/-- `ConstructedGoldPbsNttWork.wrongOutput_work_128` with the split residual. -/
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
          {execution | Residual Memory bundle code publicData privateData dummy execution} :=
  (ConstructedGoldPbsNttWork.wrongOutput_work_128 coins Memory bundle code publicData privateData dummy).trans
    (add_le_add le_rfl (mul_le_mul' le_rfl (measure_mono (fun execution failed =>
      residual_cases Memory bundle code publicData privateData dummy execution failed))))

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsRadixResidual
