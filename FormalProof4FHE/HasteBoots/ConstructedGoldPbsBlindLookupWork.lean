module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindRadixWork
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindLinearKernel
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindLookupWork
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

open ConstructedGoldPbsBlindLinearKernel (Hazard stage)
open PrivateCoinByteMachine (State)
open OracleProgram (Program bind)

theorem stopped {A M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M) (memory : M) (world : World)
    (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M) (reached : NativeGoldKeySwitchProgram.Reached M)
    (work : NativeGoldKeySwitchExtraction.Work) (progress : NativeGoldRelationOpenings.Progress M)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (outer : Program A) (observed : (run (program ctx memory) world).run.2.Sublist (run outer world).run.2)
    (dummy : Digest) (r : NativeGoldPbsRadixLoop.Receipt M) (member : r ∈ prior.prior.radix.receipts)
    (failed : ConstructedGoldPbsBlindRadixWork.Stopped ctx outer world dummy r) :
    (∃ position, Hazard outer ctx.bundle M dummy position world) ∨ GlobalReferenceBad.OtherBad outer world := by
  by_cases other : GlobalReferenceBad.OtherBad outer world
  · exact Or.inr other
  left
  obtain ⟨layout,common,⟨stop⟩⟩ := failed
  let c := r.call.context (runtime ctx) r.before
  obtain ⟨checked,framed,_,log⟩ := ConstructedGoldPbsBlindRadixExecution.receipt ctx memory world prior reached _ computed r member
  have roles := (ConstructedGoldClassicalRadixSources.initialized_roles ctx memory world prior reached work progress computed).1 r member
  have bits := (ConstructedGoldPbsBlindRadixRoots.layout ctx memory world prior reached _ computed r member).2.1
  have contextSafe : ¬ProgramContextTarget.Bad outer world := fun event => other (Or.inr (Or.inl event))
  have safe : ¬ProgramReceiptCoverage.Bad outer world := fun event => other (Or.inr (Or.inr (Or.inl event)))
  have collisionSafe : ¬ProgramReceiptCollision.Bad outer world := fun event => other (Or.inr (Or.inr (Or.inr event)))
  have models := ConstructedGoldPbsBlindLinearKernel.ready outer ctx.bundle c ctx.single ctx.batch r.memory world r.reached r.lookup
    checked (log.trans observed) framed roles contextSafe
  obtain ⟨index,atStop,reader,_,⟨first⟩⟩ := OriginalGoldLinearFirstZero.reader ctx.bundle stage c world r.reached layout outer dummy
    ctx.single common models.2.2.2 stop
  exact ⟨first.position,⟨⟨c,ctx.single,ctx.batch,r.memory,r.reached,r.lookup,checked,log.trans observed,framed,roles,bits,layout,
    common.query,common.sampled,stop,index,reader,atStop,first,rfl,safe,collisionSafe,contextSafe⟩⟩⟩

def Charged (M : Type) (bundle : Bundle) (dummy : Digest) (machine : Program State) (world : World) : Prop :=
  (∃ pos, Hazard machine bundle M dummy pos world) ∨ GlobalReferenceBad.OtherBad machine world

theorem continued (M : Type) (bundle : Bundle) (dummy : Digest) (machine : Program State) (next : State → Program State)
    (world : World) (hit : Charged M bundle dummy machine world) : Charged M bundle dummy (bind machine next) world := by
  by_cases other : GlobalReferenceBad.OtherBad (bind machine next) world
  · exact Or.inr other
  rcases hit with ⟨pos,hazard⟩ | prior
  · exact Or.inl ⟨pos,ConstructedGoldPbsBlindLinearKernel.hazard_continued next hazard
      (fun e => other (Or.inr (Or.inr (Or.inl e)))) (fun e => other (Or.inr (Or.inr (Or.inr e))))
      (fun e => other (Or.inr (Or.inl e)))⟩
  · exact Or.inr (ReferenceContinuation.other machine next world prior)

theorem lifetime_bound (coins : Measure Tape) (M : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {e : Tape × World | ∃ fuel, Charged M bundle dummy (privateProgram code publicData e.1 privateData fuel) e.2} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * ((1/(2 : ENNReal)^240) + 1/2^159) := by
  apply CompletedFirstReadKernel.lifetime_bound _ (continued M bundle dummy) coins code publicData privateData
  intro fuel
  rw [mul_add]
  unfold Charged
  simp only [Set.ofPred_or]
  apply (measure_union_le _ _).trans
  apply add_le_add
  · exact (ConstructedGoldPbsBlindLinearKernel.prefix_bound M bundle dummy coins code publicData privateData fuel).trans
      (mul_le_mul' le_rfl ConstructedGoldPbsBlindLinearKernel.rate_bound)
  · exact (PrivateCoinReferenceProbability.prefix_bound coins code publicData privateData fuel (2^160) (by positivity)).trans
      (mul_le_mul' le_rfl PrivateCoinReferenceProbability.rate_160)

def Residual {limit : optParam (Option ℕ) none} (M : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (e : Tape × World) : Prop :=
  ∃ fuel, ∃ w : ConstructedGoldPbsExperiment.Run M bundle (privateProgram code publicData e.1 privateData fuel) e.2,
    let history := (run (privateProgram code publicData e.1 privateData fuel) e.2).run.2
    ∃ reference, ConstructedGoldPbsForged.SetupWithin limit w.ctx e.2 history reference ∧
      ∃ prior reached work progress, (run (program w.ctx w.memory) e.2).run.1 = .verification prior (.verification reached (.verification work (.done progress))) ∧
        ∃ r ∈ prior.prior.radix.receipts, Lookup w.ctx e.2 dummy history r

theorem cases {limit : optParam (Option ℕ) none} (M : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (e : Tape × World)
    (failed : ConstructedGoldPbsBlindRadixWork.Residual (limit := limit) M bundle code publicData privateData dummy e) :
    (∃ fuel, Charged M bundle dummy (privateProgram code publicData e.1 privateData fuel) e.2) ∨ Residual (limit := limit) M bundle code publicData privateData dummy e := by
  obtain ⟨fuel,w,ref,setup,prior,reached,work,progress,verified,r,mem,stop | lookup⟩ := failed
  · have event := stopped w.ctx w.memory e.2 prior reached work progress verified _ w.observed dummy r mem stop
    rw [w.calibrated] at event
    exact Or.inl ⟨fuel,event⟩
  · exact Or.inr ⟨fuel,w,ref,setup,prior,reached,work,progress,verified,r,mem,lookup⟩

theorem forged_work_budget {limit : optParam (Option ℕ) none} (coins : Measure Tape) (M : Type) (bundle : Bundle) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    let W := PrivateCoinByteWork.expectedWork coins code publicData privateData
    (2 : ENNReal)^128 * (coins.prod law) {e | ConstructedGoldPbsForged.ForgedWithin limit M bundle code publicData privateData e} ≤
      (171/1024 : ENNReal)*W + (2 : ENNReal)^128 * (coins.prod law) {e | Residual (limit := limit) M bundle code publicData privateData dummy e} := by
  intro W
  have residual := (measure_mono (μ := coins.prod law)
    (s := {e | ConstructedGoldPbsBlindRadixWork.Residual (limit := limit) M bundle code publicData privateData dummy e}) (t :=
    {e : Tape × World | ∃ fuel, Charged M bundle dummy (privateProgram code publicData e.1 privateData fuel) e.2} ∪
    {e | Residual (limit := limit) M bundle code publicData privateData dummy e}) (fun e h => cases (limit := limit) M bundle code publicData privateData dummy e h)).trans
    ((measure_union_le _ _).trans (add_le_add (lifetime_bound coins M bundle code publicData privateData dummy) le_rfl))
  apply (ConstructedGoldPbsBlindRadixWork.forged_work_budget (limit := limit) coins M bundle code publicData privateData dummy).trans
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left residual (by positivity))).trans
  rw [mul_add,←add_assoc]
  apply add_le_add_left
  change 170/1024*W + 2^128*(W*(1/2^240+1/2^159)) ≤ _
  rw [mul_comm W (1/2^240+1/2^159),←mul_assoc,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [div_eq_mul_inv,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_one]
  norm_num

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindLookupWork
