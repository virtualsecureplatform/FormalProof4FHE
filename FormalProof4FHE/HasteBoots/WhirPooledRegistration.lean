module
public import FormalProof4FHE.HasteBoots.WhirPooledAverage
public import FormalProof4FHE.HasteBoots.WhirPooledVisible

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPooledRegistration
open InputIndexedOracle MeasureTheory
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeConfig (Context)
open WhirDynamicScript (Salt Bank Slot Op Reply issued bytes invalid bit)
open WhirDynamicGame (Entry Registry Realization Game advance decideReply)
open WhirDynamicLocal (publish packet decoder outage)
open WhirDynamicBinding (matchesPair)
open WhirDynamicCharge (price fault)
open WhirDynamicTrace (debit Failure)
open WhirHonestAdaptivePlan (value cost)
open WhirMultiFeedback (check)
open WhirMultiInteraction (view)
open WhirMultiObserve (Seen branch)
open WhirMultiComplete (Job)
open WhirMultiRegistration (Public)
open WhirHonestStreamEightyPublic (correct)
open OracleProgram (Program)
open WhirPooledLedger (bill alert fee problem admission)
open WhirPooledAverage (mean unitCost unitRate)
open WhirMultiRead (Tape)
open WhirDynamicScript (Plan)
open scoped Classical
noncomputable section

variable (t : Trusted) (c : Context) (j : Job) (s : Salt) (plan : Plan)

theorem atSetupWith (b r : ENNReal) (v : World) (D : World → ℕ) (H : Set World)
    (h : law H ≤ 13 * unitCost + b + mean law D * r) :
    law {w | let p := packet t c j v
             w ∈ WhirDynamicLocal.exceptional t c j p.1 (plan s p) ∨ w ∈ H} ≤
      45 * unitCost + b + mean law D * r := by
  let p := packet t c j v
  have le : law (WhirDynamicLocal.exceptional t c j p.1 (plan s p)) ≤ 1/2^128 := by
    rw [WhirDynamicLocal.exceptional,measure_toMeasurable]
    exact WhirMultiComplete.online ..
  refine (measure_union_le _ H).trans ((add_le_add le h).trans ?_)
  rw [← add_assoc,← add_assoc]
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  unfold unitCost
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_one]
  norm_num

theorem atSetup (v : World) (D : World → ℕ) (H : Set World)
    (h : law H ≤ 13 * unitCost + mean law D * unitRate) :
    law {w | let p := packet t c j v
             w ∈ WhirDynamicLocal.exceptional t c j p.1 (plan s p) ∨ w ∈ H} ≤
      45 * unitCost + mean law D * unitRate := by
  simpa using atSetupWith t c j s plan 0 unitRate v D H (by simpa using h)

theorem activateWith (b r : ENNReal) (lo : unitRate ≤ r) (D : Tape → ℕ) (H : Set Tape)
    (md : Measurable D) (mh : MeasurableSet H)
    (h : ∀ v, law {w | (v,w) ∈ H} ≤
      13 * unitCost + b + mean law (fun w => D (v,w)) * r) :
    (law.prod law) {x | let p := packet t c j x.1
                        outage t c j p.1 (plan s p) x.2 ∨ x ∈ H} ≤
      b + mean (law.prod law) (fun x => 2 + D x) * r := by
  let A := {v | ¬ WhirMultiNative.good t j.x j.y (publish t c j v)}
  let B := {x : Tape | let p := packet t c j x.1
                       x.2 ∈ WhirDynamicLocal.exceptional t c j p.1 (plan s p) ∨ x ∈ H}
  have mb : MeasurableSet B := by
    refine MeasurableSet.union ?_ mh
    exact branch (f := fun x : Tape => packet t c j x.1)
      (fun p => measurable_fst (WhirDynamicLocal.visible t c j p))
      (fun p x => x.2 ∈ WhirDynamicLocal.exceptional t c j p.1 (plan s p))
      (fun _ => measurable_snd (measurableSet_toMeasurable _ _))
  have le := WhirPooledAverage.sections law law B D mb md (45 * unitCost + b) r
    (fun v => atSetupWith t c j s plan b r v _ _ (h v))
  refine (measure_mono ?_).trans ((measure_union_le (A ×ˢ Set.univ) B).trans ?_)
  · rintro x ((fail|loss)|hit)
    · exact .inl ⟨fail,Set.mem_univ _⟩
    · exact .inr (.inl loss)
    · exact .inr (.inr hit)
  rw [Measure.prod_prod,measure_univ,mul_one,WhirPooledAverage.plus,add_mul]
  refine (add_le_add (WhirDynamicLocal.risk t c j) le).trans ?_
  rw [← add_assoc,← add_assoc,← add_assoc,add_comm b ((2 : ℕ) * r)]
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left lo bot_le)
  unfold unitRate unitCost
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofNat,ENNReal.toReal_one]
  set_option exponentiation.threshold 512 in
    norm_num


theorem activate (D : Tape → ℕ) (H : Set Tape)
    (md : Measurable D) (mh : MeasurableSet H)
    (h : ∀ v, law {w | (v,w) ∈ H} ≤
      13 * unitCost + mean law (fun w => D (v,w)) * unitRate) :
    (law.prod law) {x | let p := packet t c j x.1
                        outage t c j p.1 (plan s p) x.2 ∨ x ∈ H} ≤
      mean (law.prod law) (fun x => 2 + D x) * unitRate := by
  simpa using activateWith t c j s plan 0 unitRate le_rfl D H md mh (fun v => by simpa using h v)

end
end FormalProof4FHE.HasteBoots.WhirPooledRegistration
