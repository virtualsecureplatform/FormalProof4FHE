module
public import FormalProof4FHE.HasteBoots.WhirPooledFiber
public import FormalProof4FHE.HasteBoots.WhirPooledPrefix

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPooledSlot
open InputIndexedOracle MeasureTheory
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeConfig (Context)
open WhirDynamicScript (Salt Bank Slot Op Reply issued bytes invalid bit)
open WhirDynamicGame (Entry Registry Realization Game advance decideReply)
open WhirDynamicLocal (packet decoder outage)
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

open WhirDynamicScript (dist coins banks)
open WhirDynamicProject (predicted)
open WhirDynamicGame (project)
variable (t : Trusted) (c : Context) {n : ℕ} (z : Realization n) (i : Fin n)

theorem touched (g : Game n) (d : Registry n) (W : ℕ) :
    (∀ u, ¬ alert t c (Function.update z i u) i g d W) ∨
    (∀ u, 1 ≤ bill t c (Function.update z i u) g d W i) := by
  induction g generalizing d W with
  | stop => exact .inl fun _ => id
  | step l op f ih =>
    by_cases e : l = i
    · subst l
      cases W with
      | zero =>
        left
        intro u h
        exact (WhirPooledLedger.positive t c _ _ _).not_ge h.1
      | succ w =>
        right
        intro u
        simp only [bill,debit,ite_true]
        exact Nat.le_trans (le_min (Nat.succ_pos _) (WhirPooledLedger.positive t c _ _ _))
          (Nat.le_add_right _ _)
    · simp only [alert,bill,debit,Function.update_of_ne e,e,ite_false]
      let r := decideReply t c (z l) (d l) op
      rcases ih r (Function.update d l (advance (d l) op r)) (W-fee t c (z l) (d l) op) with h|h
      · exact .inl fun u a => a.2.elim (fun b => b.1.elim) (h u)
      · exact .inr h

theorem estimate (b ρ : ENNReal) (g : Game n) (d : Registry n) (W : ℕ)
    (h : ∀ s B, WhirPooledPrefix.affine t c z i s B b ρ g d W W) :
    dist {u | alert t c (Function.update z i u) i g d W} ≤
    b + mean dist (fun u => bill t c (Function.update z i u) g d W i) * ρ + (W : ENNReal) / 2^256 := by
  let E := {u | alert t c (Function.update z i u) i g d W}
  let D := fun u => bill t c (Function.update z i u) g d W i
  let a := project t c i z g d
  let P := {u : Slot | predicted u a W}
  have m : Measurable (fun u : Slot => Function.update z i u) := by fun_prop
  have me : MeasurableSet E := m (WhirPooledVisible.visible t c i g d W).2
  have md : Measurable D := (WhirPooledVisible.measurable t c i g d W).comp m
  have mp : MeasurableSet P := by
    have fs : Seen (fun u : Slot => u.1) := fun r => measurable_fst (measurableSet_singleton r)
    exact branch fs (fun s u => predicted (s,u.2) a W) (fun s =>
      (WhirDynamicVisible.early measurable_snd s t c W (WhirDynamicVisible.fixed a) W).2)
  refine (measure_mono (Set.subset_sdiff_union E P)).trans
    ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · apply WhirPooledAverage.sections coins banks _ D (me.diff mp) md
    intro s
    exact WhirPooledFiber.affine (law.prod law) s _ (fun B => D (s,B))
      (measurable_prodMk_left (me.diff mp)) (md.comp measurable_prodMk_left) b ρ
      (fun B => h s B)
  · unfold WhirDynamicScript.dist
    rw [← Measure.prod_swap,Measure.map_apply measurable_swap mp]
    exact WhirDynamicFiber.sections banks coins _ (measurable_swap mp) _
        fun B => WhirDynamicProject.predict B a W

theorem slot (g : Game n) (d : Registry n) (W : ℕ)
    (empty : d i = none) (hi : W ≤ 2^48) :
    dist {u | alert t c (Function.update z i u) i g d W} ≤
    mean dist (fun u => bill t c (Function.update z i u) g d W i) * (unitRate + unitCost) := by
  let D := fun u => bill t c (Function.update z i u) g d W i
  rcases touched t c z i g d W with h|h
  · exact (measure_mono (t := ∅) (fun u hu => (h u hu).elim)).trans (by simp)
  have one : 1 ≤ mean dist D := by
    simpa [mean] using WhirPooledAverage.mono dist (D := fun _ => 1) (F := D) h
  have le := estimate t c z i 0 unitRate g d W (fun s B => by
    simpa only [WhirPooledPrefix.affine,zero_add,WhirPooledPrefix.safe] using
      WhirPooledPrefix.prefixBound t c z i s B g d W W empty le_rfl hi)
  rw [zero_add] at le
  rw [mul_add]
  refine le.trans (add_le_add le_rfl ?_)
  have hW : W ≤ 2^123 := by omega
  refine (ENNReal.div_le_div_right (show (W : ENNReal) ≤ 2^123 by exact_mod_cast hW) _).trans ?_
  have eq : (2:ENNReal)^123 / 2^256 = unitCost := by
    unfold unitCost
    rw [ENNReal.div_eq_div_iff (by positivity) (by finiteness)
      (by positivity) (by finiteness),mul_one,← pow_add]
  rw [eq]
  simpa using mul_le_mul_of_nonneg_right one (show 0 ≤ unitCost from bot_le)

end
end FormalProof4FHE.HasteBoots.WhirPooledSlot
