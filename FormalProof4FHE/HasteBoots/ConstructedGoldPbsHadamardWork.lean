module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardOpening
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEquality
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardWork
open ConstructedGoldPbsBlindSplit
open ConstructedGoldPbsForged (Forged Setup)
open ConstructedGoldPbsExperiment (Run)
open ConstructedGoldPbsHadamardExposure (reader)
open ConstructedGoldPbsIncrementSplit (nttRoot)
open ClassicalGoldRoleBundle (Bundle)
open PrivateCoinByteMachine (Instruction)
open PrivateCoinReplay (Tape)
open InterpreterScalarLifetime (privateProgram)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open OracleProgram (run)
open MeasureTheory
noncomputable section

def Reduction {M : Type} (bundle : Bundle) (dummy : Digest) (world : World) (history : List NativeTranscript.Observation)
    (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M) : Prop :=
  let before := prior.prior.prior
  let c := before.built.context
  let machine := before.machine.inner
  let source := NativeGoldRelationCandidates.tables (reader bundle dummy) history c.shape before.prepared.keys.val
  ∃ info, NativeGoldPackedZeroPreflight.metadata c.shape = some info ∧ ∃ admitted draw first initial points,
    ∃ facts : NativeGoldSingleFirstData.Facts world c.shape c.proof.zero machine draw first initial points,
    ∃ count widths, NativeGoldSingleZeroRecovery.FirstHiding world c.shape c.proof.zero machine info admitted
      draw first initial points facts count widths source ∨
      NativeGoldSingleTailRecovery.RootEvent world c.shape c.proof.zero machine info admitted
        (NativeGoldSingleFirstTailSource.reduced world c.shape c.proof.zero machine draw first initial points facts source)

def Residual {limit : optParam (Option ℕ) none} (M : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (e : Tape × World) : Prop :=
  ∃ fuel, ∃ w : Run M bundle (privateProgram code publicData e.1 privateData fuel) e.2,
    let history := (run (privateProgram code publicData e.1 privateData fuel) e.2).run.2
    let source := tables dummy e.2 history w.ctx
    ∃ reference, ConstructedGoldPbsForged.SetupWithin limit w.ctx e.2 history reference ∧
      (WrongMonomialProduct (nttRoot w.ctx.runtime.tables) source w.ctx ∨ WrongCoefficientDigits source ∨
       ∃ prior reached work progress, (run (ConstructedGoldClassicalStandardEntry.program w.ctx w.memory) e.2).run.1 =
         .verification prior (.verification reached (.verification work (.done progress))) ∧ Reduction w.ctx.bundle dummy e.2 history prior)

theorem cases {limit : optParam (Option ℕ) none} (M : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (e : Tape × World)
    (failed : ConstructedGoldPbsBlindNttWork.Residual (limit := limit) M bundle code publicData privateData dummy e) :
    ConstructedGoldPbsHadamardOpening.Failure M bundle code publicData privateData dummy e ∨
    (∃ fuel, FirstReadMissKernel.Joint (NativeGoldRelationCandidates.family (NativeGoldRelationCandidates.keyed
      (reader bundle dummy)) 4 18) code publicData privateData fuel e) ∨ Residual (limit := limit) M bundle code publicData privateData dummy e := by
  obtain ⟨fuel,w,ref,setup,mono | digit | product⟩ := failed
  · exact Or.inr (Or.inr ⟨fuel,w,ref,setup,Or.inl mono⟩)
  · exact Or.inr (Or.inr ⟨fuel,w,ref,setup,Or.inr (Or.inl digit)⟩)
  obtain ⟨prior,reached,work,progress,verified⟩ := w.accepted
  let outer := privateProgram code publicData e.1 privateData fuel
  rcases ConstructedGoldPbsHadamardExposure.cases w.ctx w.memory e.2 prior _ verified dummy _ product with unmatched |
    ⟨info,metadata,admitted,draw,first,initial,points,facts,_,_,count,widths,equality | hidden | tail⟩
  · left
    rcases ConstructedGoldPbsHadamardOpening.witness w.ctx w.memory e.2 prior reached _ verified dummy _
      ((OracleProgram.run_replay outer).truthful e.2) w.observed unmatched with ⟨profile,covered⟩ | root
    · right
      rw [w.calibrated] at covered
      refine ⟨profile,fuel,?_⟩
      rw [PrivateCoinByteLineage.history_run]
      exact covered
    · exact Or.inl ⟨fuel,root⟩
  · have event := ConstructedGoldPbsHadamardEquality.event w.ctx w.memory e.2 prior reached _ verified dummy outer
      w.observed admitted points facts.equalityCount facts.equalityWidths facts.equalities equality
    rw [w.calibrated] at event
    exact Or.inr (Or.inl ⟨fuel,event⟩)
  · exact Or.inr (Or.inr ⟨fuel,w,ref,setup,Or.inr (Or.inr ⟨prior,reached,work,progress,verified,
      info,metadata,admitted,draw,first,initial,points,facts,count,widths,Or.inl hidden⟩)⟩)
  · exact Or.inr (Or.inr ⟨fuel,w,ref,setup,Or.inr (Or.inr ⟨prior,reached,work,progress,verified,
      info,metadata,admitted,draw,first,initial,points,facts,count,widths,Or.inr tail⟩)⟩)

theorem forged_work_budget {limit : optParam (Option ℕ) none} (coins : Measure Tape) (M : Type) (bundle : Bundle) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    let W := PrivateCoinByteWork.expectedWork coins code publicData privateData
    (2 : ENNReal)^128 * (coins.prod law) {e | ConstructedGoldPbsForged.ForgedWithin limit M bundle code publicData privateData e} ≤
      (160/1024 : ENNReal)*W + (2 : ENNReal)^128 * (coins.prod law) {e | Residual (limit := limit) M bundle code publicData privateData dummy e} := by
  intro W
  have residual := (measure_mono (μ := coins.prod law)
    (s := {e | ConstructedGoldPbsBlindNttWork.Residual (limit := limit) M bundle code publicData privateData dummy e}) (t :=
    {e | ConstructedGoldPbsHadamardOpening.Failure M bundle code publicData privateData dummy e} ∪
    ({e | ∃ fuel, FirstReadMissKernel.Joint (NativeGoldRelationCandidates.family (NativeGoldRelationCandidates.keyed
      (reader bundle dummy)) 4 18) code publicData privateData fuel e} ∪ {e | Residual (limit := limit) M bundle code publicData privateData dummy e}))
    (fun e h => cases (limit := limit) M bundle code publicData privateData dummy e h)).trans
    ((measure_union_le _ _).trans (add_le_add (ConstructedGoldPbsHadamardOpening.lifetime_bound M bundle coins code publicData privateData dummy)
      ((measure_union_le _ _).trans (add_le_add (ConstructedGoldPbsHadamardEquality.lifetime_bound bundle dummy coins code publicData privateData) le_rfl))))
  apply (ConstructedGoldPbsBlindNttWork.forged_work_budget (limit := limit) coins M bundle code publicData privateData dummy).trans
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left residual (by positivity))).trans
  change 155/1024*W + 2^128*(W*(1/2^136)+(W*(1/2^236)+_)) ≤ _
  rw [mul_add,mul_add,←add_assoc,←add_assoc]
  apply add_le_add_left
  rw [mul_comm W (1/2^136),mul_comm W (1/2^236),←mul_assoc,←mul_assoc,←add_mul,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [div_eq_mul_inv,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_one]
  norm_num

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardWork
