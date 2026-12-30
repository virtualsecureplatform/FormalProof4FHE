module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindRadixOpening
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindRadixWork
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

open ConstructedGoldPbsBlindRadixLookup (runtime Lookup)
open ConstructedGoldClassicalStandardEntry (program)

def Stopped {A M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M) (outer : OracleProgram.Program A)
    (world : World) (dummy : Digest) (r : NativeGoldPbsRadixLoop.Receipt M) : Prop :=
  let c := r.call.context (runtime ctx) r.before
  let lin := NativeGoldRadixProgram.linearContext c r.reached.assembly r.reached.relations
  ∃ layout, ∃ common : OriginalGoldLinearValues.Common ctx.bundle .coefficients outer dummy lin ctx.single world r.reached.linearWork r.reached.linear,
    Nonempty (OriginalGoldLinearFirstZero.Stop ctx.bundle .coefficients c world r.reached layout outer dummy ctx.single common)

def Residual {limit : optParam (Option ℕ) none} (M : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (e : Tape × World) : Prop :=
  ∃ fuel, ∃ w : ConstructedGoldPbsExperiment.Run M bundle (privateProgram code publicData e.1 privateData fuel) e.2,
    let history := (run (privateProgram code publicData e.1 privateData fuel) e.2).run.2
    ∃ reference, ConstructedGoldPbsForged.SetupWithin limit w.ctx e.2 history reference ∧
      ∃ prior reached work progress, (run (program w.ctx w.memory) e.2).run.1 = .verification prior (.verification reached (.verification work (.done progress))) ∧
        ∃ r ∈ prior.prior.radix.receipts, Stopped w.ctx (privateProgram code publicData e.1 privateData fuel) e.2 dummy r ∨ Lookup w.ctx e.2 dummy history r

theorem cases {limit : optParam (Option ℕ) none} (M : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (e : Tape × World)
    (failed : ConstructedGoldPbsBlindRadixLookup.Residual (limit := limit) M bundle code publicData privateData dummy e) :
    ConstructedGoldPbsHadamardOpening.Failure M bundle code publicData privateData dummy e ∨
      Residual (limit := limit) M bundle code publicData privateData dummy e := by
  obtain ⟨fuel,w,ref,setup,prior,reached,work,progress,verified,r,member,failed⟩ := failed
  let outer := privateProgram code publicData e.1 privateData fuel
  rcases failed with linear | lookup
  · obtain ⟨layout,common,mismatch | stop⟩ := ConstructedGoldPbsBlindRadixExecution.reduction w.ctx w.memory e.2 prior reached work progress verified
      outer w.observed dummy r member linear
    · obtain ⟨factor,wrong⟩ := mismatch
      rcases ConstructedGoldPbsBlindRadixOpening.witness w.ctx w.memory e.2 prior reached work progress verified outer w.observed dummy
        r member layout common factor wrong with ⟨profile,covered⟩ | root
      · left
        right
        rw [w.calibrated] at covered
        refine ⟨profile,fuel,?_⟩
        rw [PrivateCoinByteLineage.history_run]
        exact covered
      · exact Or.inl (Or.inl ⟨fuel,root⟩)
    · exact Or.inr ⟨fuel,w,ref,setup,prior,reached,work,progress,verified,r,member,Or.inl ⟨layout,common,stop⟩⟩
  · exact Or.inr ⟨fuel,w,ref,setup,prior,reached,work,progress,verified,r,member,Or.inr lookup⟩

theorem forged_work_budget {limit : optParam (Option ℕ) none} (coins : Measure Tape) (M : Type) (bundle : Bundle) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    let W := PrivateCoinByteWork.expectedWork coins code publicData privateData
    (2 : ENNReal)^128 * (coins.prod law) {e | ConstructedGoldPbsForged.ForgedWithin limit M bundle code publicData privateData e} ≤
      (170/1024 : ENNReal)*W + (2 : ENNReal)^128 * (coins.prod law) {e | Residual (limit := limit) M bundle code publicData privateData dummy e} := by
  intro W
  have residual := (measure_mono (μ := coins.prod law)
    (s := {e | ConstructedGoldPbsBlindRadixLookup.Residual (limit := limit) M bundle code publicData privateData dummy e}) (t :=
    {e | ConstructedGoldPbsHadamardOpening.Failure M bundle code publicData privateData dummy e} ∪
    {e | Residual (limit := limit) M bundle code publicData privateData dummy e}) (fun e h => cases (limit := limit) M bundle code publicData privateData dummy e h)).trans
    ((measure_union_le _ _).trans (add_le_add (ConstructedGoldPbsHadamardOpening.lifetime_bound M bundle coins code publicData privateData dummy) le_rfl))
  apply (ConstructedGoldPbsBlindRadixLookup.forged_work_budget (limit := limit) coins M bundle code publicData privateData dummy).trans
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left residual (by positivity))).trans
  rw [mul_add,←add_assoc]
  apply add_le_add_left
  change 166/1024*W + 2^128*(W*(1/2^136)) ≤ _
  rw [mul_comm W (1/2^136),←mul_assoc,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [div_eq_mul_inv,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_one]
  norm_num

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindRadixWork
