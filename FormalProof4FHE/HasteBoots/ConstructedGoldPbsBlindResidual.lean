module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsLookupWork
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindFrontend
@[expose] public section

/-! Wrong-output bound of the calibrated native Goldilocks PBS verifier with
the unbounded residual split along the blind-rotation links.

Claimed: `residual_links` (the residual of `ConstructedGoldPbsLookupWork` is
contained in `Residual`, the same accepted decoded witness with one of the
ten named sub-residuals of `ConstructedGoldPbsBlindSplit.Chain` on the
candidate tables of its roots in the machine history; the public frontend
case is excluded by `ConstructedGoldPbsBlindFrontend.frontend`), and `wrongOutput_work_128`, the bound of
`ConstructedGoldPbsLookupWork.wrongOutput_work_128` with that residual. The
rates are unchanged and no hypothesis is added.

Not claimed: any bound for `Residual` or for any single sub-residual; any
bound for runs outside `Budgeted`; binding of the bootstrapping-key roots. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindResidual
open ConstructedGoldPbsLookupWork (Budgeted)
open ConstructedGoldPbsBlindSplit (Chain tables)
open ConstructedGoldPbsIncrementSplit (nttRoot)
open ConstructedGoldPbsExperiment (Run)
open ConstructedGoldPbsSetupResidual (Decoded WrongOutput)
open ClassicalGoldRoleBundle (Bundle)
open ConstructedGoldClassicalStandardEntry (program)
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

/-- Everything not yet bounded: an accepted wrong-output witness under the
honest setup with a broken blind-rotation link on the candidate tables of its
roots in the machine history. -/
def Residual (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ witness : Run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ reference, Decoded witness.ctx execution.2
        (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2 reference ∧
      ∃ (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
        (_ : (run (program witness.ctx witness.memory) execution.2).run.1 =
          .verification prior (.verification reached (.verification work (.done progress)))),
        Chain (nttRoot witness.ctx.runtime.tables)
          (tables dummy execution.2 (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2 witness.ctx)
          witness.ctx reference

/-- The earlier residual is contained in the split residual, with the same witness. -/
theorem residual_links (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : ConstructedGoldPbsLookupWork.Residual Memory bundle code publicData privateData execution) :
    Residual Memory bundle code publicData privateData dummy execution := by
  obtain ⟨fuel,witness,reference,decoded,prior,reached,work,progress,computed,blind⟩ := failed
  exact ⟨fuel,witness,reference,decoded,prior,reached,work,progress,computed,
    ConstructedGoldPbsBlindFrontend.chain dummy _ witness.ctx witness.memory execution.2 prior _ computed reference
      decoded.2.1.1 decoded.2.1.2.1 decoded.1 blind⟩

/-- The bound of `ConstructedGoldPbsLookupWork.wrongOutput_work_128` with the split residual. -/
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
          {execution | Residual Memory bundle code publicData privateData dummy execution} :=
  (ConstructedGoldPbsLookupWork.wrongOutput_work_128 coins Memory bundle code publicData privateData dummy).trans
    (add_le_add le_rfl (mul_le_mul' le_rfl (measure_mono
      (fun execution failed => residual_links Memory bundle code publicData privateData dummy execution failed))))

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindResidual
