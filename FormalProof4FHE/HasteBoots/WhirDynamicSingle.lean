module
public import FormalProof4FHE.HasteBoots.WhirDynamicVisible

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirDynamicSingle
open MeasureTheory InputIndexedOracle
open WhirMultiRead (Tape)
open WhirMultiObserve (Seen branch)
open WhirMultiRegistration (Public install)
open WhirMultiNative (good verifier)
open WhirMultiComplete (Job loss)
open WhirMultiHonest (Choice)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeConfig (Context)
open WhirHonestAdaptivePlan (cost value)
open WhirMultiInteraction (Strategy succeeds view)
open WhirMultiService (work)
open OracleProgram (Program)
open scoped Classical
noncomputable section
open WhirDynamicLocal (publish outage decoder)
open WhirDynamicScript
open WhirMultiInteraction (Budget)
open WhirMultiFeedback (check)
open WhirHonestStreamEightyPublic (correct)

open WhirDynamicProject (predicted predict clean)
open WhirDynamicVisible (early fixed)
open WhirDynamicFiber (sections fiber)
variable (t : Trusted) (c : Context) (W k : ℕ) (a : Script)

theorem single :
    dist {u | before t c u W a k} ≤
      ((W+2 : ℕ) : ENNReal) / 2^128 + (k : ENNReal) / 2^256 := by
  let P := {u : Slot | predicted u a k}
  let E := {u : Slot | before t c u W a k}
  have m : MeasurableSet E ∧ MeasurableSet P := by
    have h : Seen (fun u : Slot => u.1) := fun r =>
      measurable_fst (measurableSet_singleton r)
    exact ⟨branch h (fun s u => before t c (s,u.2) W a k) (fun s =>
      (early measurable_snd s t c W (fixed a) k).1),
      branch h (fun s u => predicted (s,u.2) a k) (fun s =>
      (early measurable_snd s t c W (fixed a) k).2)⟩
  refine (measure_mono (Set.subset_sdiff_union E P)).trans
    ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · apply sections coins banks _ (m.1.diff m.2)
    intro s
    exact fiber (law.prod law) s _ (measurable_prodMk_left (m.1.diff m.2)) _
      (fun z => clean s z t c W a k)
  · unfold WhirDynamicScript.dist
    rw [← Measure.prod_swap,Measure.map_apply measurable_swap m.2]
    exact sections banks coins _ (measurable_swap m.2) _ fun z => predict z a k

theorem allowance (limit : k ≤ 2^128) :
    dist {u | before t c u W a k} ≤ ((W+3 : ℕ) : ENNReal) / 2^128 := by
  have le : (k : ENNReal) / 2^256 ≤ 1 / 2^128 := by
    refine (ENNReal.div_le_div_right (show (k : ENNReal) ≤ 2^128 by exact_mod_cast limit) _).trans ?_
    apply le_of_eq
    rw [ENNReal.div_eq_div_iff (by positivity) (by finiteness)
      (by positivity) (by finiteness),mul_one,← pow_add]
  exact (single t c W k a).trans ((add_le_add le_rfl le).trans
    (by rw [← ENNReal.add_div,← Nat.cast_one (R := ENNReal),← Nat.cast_add]))

end
end FormalProof4FHE.HasteBoots.WhirDynamicSingle
