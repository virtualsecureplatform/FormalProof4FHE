module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsSetupResidual
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductFrames
@[expose] public section

/-! Wrong-output bound of the calibrated native Goldilocks PBS verifier under
the honest-setup decoding, with the unframed-factor case removed.

The event `WrongOutput`, its hypothesis `Decoded` and all rates are those of
`ConstructedGoldPbsSetupResidual`. By `ConstructedGoldPbsProductFrames.standard`
no factor opening of an accepted standard-entry run is unframed, so the
residual of that module is contained in the smaller `Residual` here.

Claimed: the inclusion `residual_framed`, the pointwise case split `cases`,
and the two bounds with unchanged rates. Not claimed: any bound for
`Residual` (wrong claimed accumulator, `WrongDigits`, `WrongProduct`,
`WrongTransform`); binding of the bootstrapping-key roots. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsFramedProductResidual
open ConstructedGoldPbsExperiment (Run)
open ConstructedGoldPbsSetupResidual (Decoded WrongOutput Links)
open ConstructedGoldPbsStageSplit (BlindResidual)
open ConstructedGoldPbsAmbientSplit (View)
open ConstructedGoldPbsIncrementSplit (Factors)
open ConstructedGoldPbsOpeningWork (OpeningCase)
open ConstructedGoldPbsAlgebraicWork (AlgebraicCase)
open ConstructedGoldPbsHidingWork (HidingCase)
open ConstructedGoldPbsTailWork (TailCase)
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

/-- Everything not yet bounded: a wrong-output witness under the honest setup
with a wrong claimed accumulator, or, for source views of the final
coefficient source and of all key-product factors in the machine history, a
wrong digit source, product or result transform. -/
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

/-- The earlier residual has no unframed case on accepted runs. -/
theorem residual_framed (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : ConstructedGoldPbsSetupResidual.Residual Memory bundle code publicData privateData dummy execution) :
    Residual Memory bundle code publicData privateData dummy execution := by
  obtain ⟨fuel,witness,reference,decoded,prior,reached,work,progress,computed,blind | unframed | rest⟩ := failed
  · exact ⟨fuel,witness,reference,decoded,prior,reached,work,progress,computed,Or.inl blind⟩
  · exact (ConstructedGoldPbsProductFrames.standard witness.ctx witness.memory execution.2 prior reached work progress computed
      unframed).elim
  · exact ⟨fuel,witness,reference,decoded,prior,reached,work,progress,computed,Or.inr rest⟩

/-- Every wrong-output execution under the honest setup is the machine-history
hash event, an opening case outside it, an equality-point case, a hiding or
tail case, or residual. -/
theorem cases (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : WrongOutput Memory bundle code publicData privateData execution) :
    (∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution) ∨
      (OpeningCase Memory bundle code publicData privateData dummy execution ∧
        ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution) ∨
      AlgebraicCase Memory bundle decodeTables code publicData privateData dummy execution ∨
      (HidingCase Memory bundle code publicData privateData dummy execution ∨
        TailCase Memory bundle code publicData privateData dummy execution) ∨
      Residual Memory bundle code publicData privateData dummy execution := by
  rcases ConstructedGoldPbsSetupResidual.cases Memory bundle code publicData privateData dummy execution failed with
    hash | opening | algebraic | hidden | residual
  · exact Or.inl hash
  · exact Or.inr (Or.inl opening)
  · exact Or.inr (Or.inr (Or.inl algebraic))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hidden)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (residual_framed Memory bundle code publicData privateData dummy execution residual))))

/-- Partial union bound under the honest setup, with the charged rate of
`ConstructedGoldPbsSetupResidual.wrongOutput_bound`; no bound is claimed for
the residual. -/
theorem wrongOutput_bound (coins : Measure Tape) (Memory : Type) (bundle : Bundle)
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution | WrongOutput Memory bundle code publicData privateData execution} ≤
      (ConstructedGoldPbsAlgebraicWork.rate + ConstructedGoldPbsTailWork.rate) *
          PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (coins.prod law) {execution | Residual Memory bundle code publicData privateData dummy execution} :=
  (ConstructedGoldPbsSetupResidual.wrongOutput_bound coins Memory bundle code publicData privateData dummy).trans
    (add_le_add le_rfl (measure_mono (fun execution failed =>
      residual_framed Memory bundle code publicData privateData dummy execution failed)))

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
          {execution | Residual Memory bundle code publicData privateData dummy execution} :=
  (ConstructedGoldPbsSetupResidual.wrongOutput_work_128 coins Memory bundle code publicData privateData dummy).trans
    (add_le_add le_rfl (mul_le_mul' le_rfl (measure_mono (fun execution failed =>
      residual_framed Memory bundle code publicData privateData dummy execution failed))))

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsFramedProductResidual
