module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsMonomialOpening
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsDigitWork
open ConstructedGoldPbsBlindSplit (tables WrongCoefficientDigits)
open ConstructedGoldPbsForged (Forged Setup)
open ConstructedGoldPbsExperiment (Run)
open ClassicalGoldRoleBundle (Bundle)
open NativeRootMessage (Digest)
open PrivateCoinByteMachine (Instruction)
open PrivateCoinReplay (Tape)
open InterpreterScalarLifetime (privateProgram)
open InputIndexedOracle (Input World law)
open OracleProgram (run)
open MeasureTheory
noncomputable section

def Residual {limit : optParam (Option ℕ) none} (M : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (e : Tape × World) : Prop :=
  ∃ fuel, ∃ w : Run M bundle (privateProgram code publicData e.1 privateData fuel) e.2,
    let history := (run (privateProgram code publicData e.1 privateData fuel) e.2).run.2
    ∃ reference, ConstructedGoldPbsForged.SetupWithin limit w.ctx e.2 history reference ∧ WrongCoefficientDigits (tables dummy e.2 history w.ctx)

theorem cases {limit : optParam (Option ℕ) none} (M : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (e : Tape × World)
    (failed : ConstructedGoldPbsMonomialWork.Residual (limit := limit) M bundle code publicData privateData dummy e) :
    ConstructedGoldPbsHadamardOpening.Failure M bundle code publicData privateData dummy e ∨
      Residual (limit := limit) M bundle code publicData privateData dummy e := by
  obtain ⟨fuel,w,ref,setup,digit | ⟨prior,reached,work,progress,verified,opening⟩⟩ := failed
  · exact Or.inr ⟨fuel,w,ref,setup,digit⟩
  left
  let outer := privateProgram code publicData e.1 privateData fuel
  rcases ConstructedGoldPbsMonomialOpening.witness w.ctx w.memory e.2 prior reached _ verified dummy _
    ((OracleProgram.run_replay outer).truthful e.2) w.observed opening with ⟨profile,covered⟩ | root
  · right
    rw [w.calibrated] at covered
    refine ⟨profile,fuel,?_⟩
    rw [PrivateCoinByteLineage.history_run]
    exact covered
  · exact Or.inl ⟨fuel,root⟩

theorem forged_work_budget {limit : optParam (Option ℕ) none} (coins : Measure Tape) (M : Type) (bundle : Bundle) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    let W := PrivateCoinByteWork.expectedWork coins code publicData privateData
    (2 : ENNReal)^128 * (coins.prod law) {e | ConstructedGoldPbsForged.ForgedWithin limit M bundle code publicData privateData e} ≤
      (166/1024 : ENNReal)*W + (2 : ENNReal)^128 * (coins.prod law) {e | Residual (limit := limit) M bundle code publicData privateData dummy e} := by
  intro W
  have residual := (measure_mono (μ := coins.prod law)
    (s := {e | ConstructedGoldPbsMonomialWork.Residual (limit := limit) M bundle code publicData privateData dummy e}) (t :=
    {e | ConstructedGoldPbsHadamardOpening.Failure M bundle code publicData privateData dummy e} ∪
    {e | Residual (limit := limit) M bundle code publicData privateData dummy e}) (fun e h => cases (limit := limit) M bundle code publicData privateData dummy e h)).trans
    ((measure_union_le _ _).trans (add_le_add (ConstructedGoldPbsHadamardOpening.lifetime_bound M bundle coins code publicData privateData dummy) le_rfl))
  apply (ConstructedGoldPbsMonomialWork.forged_work_budget (limit := limit) coins M bundle code publicData privateData dummy).trans
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left residual (by positivity))).trans
  rw [mul_add,←add_assoc]
  apply add_le_add_left
  change 162/1024*W + 2^128*(W*(1/2^136)) ≤ _
  rw [mul_comm W (1/2^136),←mul_assoc,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [div_eq_mul_inv,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_one]
  norm_num

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsDigitWork
