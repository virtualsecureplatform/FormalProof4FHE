module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardZero
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindProductWork
open ConstructedGoldPbsBlindSplit
open ConstructedGoldPbsForged (Forged Setup)
open ConstructedGoldPbsExperiment (Run)
open ConstructedGoldPbsHadamardExposure (reader)
open ConstructedGoldPbsIncrementSplit (nttRoot)
open ClassicalGoldRoleBundle (Bundle)
open NativeRootMessage (Digest)
open PrivateCoinByteMachine (Instruction State)
open PrivateCoinReplay (Tape)
open InterpreterScalarLifetime (privateProgram)
open InputIndexedOracle (Input World law)
open OracleProgram (Program bind run)
open MeasureTheory
noncomputable section

abbrev candidates (bundle : Bundle) (dummy : Digest) := NativeGoldRelationCandidates.keyed (reader bundle dummy)

def Charged (bundle : Bundle) (dummy : Digest) (machine : Program State) (world : World) : Prop :=
  (∃ pos, NativeGoldRelationHidingKernel.Hazard machine (candidates bundle dummy) ConstructedGoldPbsHidingKernel.rate pos world) ∨
  (∃ pos, NativeGoldRelationTailKernel.Hazard machine (candidates bundle dummy) 18 ConstructedGoldPbsTailKernel.roundRate pos world) ∨
    GlobalReferenceBad.OtherBad machine world

theorem charged_continued (bundle : Bundle) (dummy : Digest) (machine : Program State) (next : State → Program State)
    (world : World) (occurred : Charged bundle dummy machine world) : Charged bundle dummy (bind machine next) world := by
  by_cases other : GlobalReferenceBad.OtherBad (bind machine next) world
  · exact Or.inr (Or.inr other)
  rcases occurred with ⟨position,member,⟨witness⟩⟩ | ⟨position,member,round,⟨witness⟩⟩ | extraction
  · exact Or.inl ⟨position,member,NativeGoldRelationHidingKernel.continued witness next
      (fun coverage => other (Or.inr (Or.inr (Or.inl coverage))))
      (fun collision => other (Or.inr (Or.inr (Or.inr collision))))⟩
  · exact Or.inr (Or.inl ⟨position,member,round,NativeGoldRelationTailKernel.continued witness next
      (fun coverage => other (Or.inr (Or.inr (Or.inl coverage))))
      (fun collision => other (Or.inr (Or.inr (Or.inr collision))))⟩)
  · exact Or.inr (Or.inr (ReferenceContinuation.other machine next world extraction))


def rate : ENNReal := ConstructedGoldPbsHidingKernel.rate + (18*ConstructedGoldPbsTailKernel.roundRate + 1/2^159)

theorem lifetime_bound (coins : Measure Tape) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {e : Tape × World | ∃ fuel, Charged bundle dummy (privateProgram code publicData e.1 privateData fuel) e.2} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * rate := by
  apply CompletedFirstReadKernel.lifetime_bound _ (charged_continued bundle dummy) coins code publicData privateData
  intro fuel
  unfold rate
  rw [mul_add,mul_add]
  unfold Charged
  simp only [Set.ofPred_or]
  apply (measure_union_le _ _).trans
  apply add_le_add
  · exact CompletedFirstReadKernel.prefix_bound _ _ (fun machine pos world => NativeGoldRelationHidingKernel.conditional machine
      (candidates bundle dummy) (NativeGoldRelationCandidates.keyed_size _) _ pos world) coins code publicData privateData fuel
  · apply (measure_union_le _ _).trans
    apply add_le_add
    · exact CompletedFirstReadKernel.prefix_bound _ _ (fun machine pos world => NativeGoldRelationTailKernel.conditional machine
        (candidates bundle dummy) (NativeGoldRelationCandidates.keyed_size _) 18 _ pos world) coins code publicData privateData fuel
    · exact (PrivateCoinReferenceProbability.prefix_bound coins code publicData privateData fuel (2^160) (by positivity)).trans
        (mul_le_mul' le_rfl PrivateCoinReferenceProbability.rate_160)

def Residual {limit : optParam (Option ℕ) none} (M : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (e : Tape × World) : Prop :=
  ∃ fuel, ∃ w : Run M bundle (privateProgram code publicData e.1 privateData fuel) e.2,
    let history := (run (privateProgram code publicData e.1 privateData fuel) e.2).run.2
    let source := tables dummy e.2 history w.ctx
    ∃ reference, ConstructedGoldPbsForged.SetupWithin limit w.ctx e.2 history reference ∧
      (WrongMonomialProduct (nttRoot w.ctx.runtime.tables) source w.ctx ∨ WrongCoefficientDigits source)

theorem cases {limit : optParam (Option ℕ) none} (M : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (e : Tape × World)
    (failed : ConstructedGoldPbsHadamardWork.Residual (limit := limit) M bundle code publicData privateData dummy e) :
    (∃ fuel, Charged bundle dummy (privateProgram code publicData e.1 privateData fuel) e.2) ∨
      Residual (limit := limit) M bundle code publicData privateData dummy e := by
  obtain ⟨fuel,w,ref,setup,mono | digit | ⟨prior,reached,work,progress,verified,reduction⟩⟩ := failed
  · exact Or.inr ⟨fuel,w,ref,setup,Or.inl mono⟩
  · exact Or.inr ⟨fuel,w,ref,setup,Or.inr digit⟩
  obtain ⟨info,_,admitted,draw,first,initial,points,facts,count,widths,hidden | tail⟩ := reduction
  · rcases ConstructedGoldPbsHadamardZero.hiding_event w.memory _ w.observed verified info admitted draw first initial points
        facts count widths hidden with hazard | other
    · rw [w.calibrated] at hazard
      exact Or.inl ⟨fuel,Or.inl hazard⟩
    · exact Or.inl ⟨fuel,Or.inr (Or.inr other)⟩
  · rcases ConstructedGoldPbsHadamardZero.tail_event w.memory _ w.observed verified info admitted draw first initial points
        facts tail with hazard | other
    · rw [w.calibrated] at hazard
      exact Or.inl ⟨fuel,Or.inr (Or.inl hazard)⟩
    · exact Or.inl ⟨fuel,Or.inr (Or.inr other)⟩

theorem forged_work_budget {limit : optParam (Option ℕ) none} (coins : Measure Tape) (M : Type) (bundle : Bundle) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    let W := PrivateCoinByteWork.expectedWork coins code publicData privateData
    (2 : ENNReal)^128 * (coins.prod law) {e | ConstructedGoldPbsForged.ForgedWithin limit M bundle code publicData privateData e} ≤
      (161/1024 : ENNReal)*W + (2 : ENNReal)^128 * (coins.prod law) {e | Residual (limit := limit) M bundle code publicData privateData dummy e} := by
  intro W
  have residual := (measure_mono (μ := coins.prod law)
    (s := {e | ConstructedGoldPbsHadamardWork.Residual (limit := limit) M bundle code publicData privateData dummy e}) (t :=
    {e : Tape × World | ∃ fuel, Charged bundle dummy (privateProgram code publicData e.1 privateData fuel) e.2} ∪
    {e | Residual (limit := limit) M bundle code publicData privateData dummy e}) (fun e h => cases (limit := limit) M bundle code publicData privateData dummy e h)).trans
    ((measure_union_le _ _).trans (add_le_add (lifetime_bound coins bundle code publicData privateData dummy) le_rfl))
  apply (ConstructedGoldPbsHadamardWork.forged_work_budget (limit := limit) coins M bundle code publicData privateData dummy).trans
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left residual (by positivity))).trans
  rw [mul_add,←add_assoc]
  apply add_le_add_left
  change 160/1024*W + 2^128*(W*rate) ≤ _
  rw [mul_comm W rate,←mul_assoc,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have round : 18*ConstructedGoldPbsTailKernel.roundRate ≤ 3*ConstructedGoldPbsTailKernel.rate := by
    unfold ConstructedGoldPbsTailKernel.rate
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have upper := add_le_add ConstructedGoldPbsHidingKernel.rate_le
    (add_le_add (round.trans (mul_le_mul' le_rfl ConstructedGoldPbsTailKernel.rate_le)) (le_refl (1/(2 : ENNReal)^159)))
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left upper (by positivity))).trans
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [div_eq_mul_inv,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_one]
  norm_num

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindProductWork
