module
public import FormalProof4FHE.HasteBoots.WhirMultiDomains

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirDynamicFiber
open MeasureTheory
open scoped Classical
noncomputable section

variable {A X : Type} [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure A) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem sections (E : Set (A × X)) (m : MeasurableSet E) (b : ENNReal)
    (h : ∀ a, ν {x | (a,x) ∈ E} ≤ b) : (μ.prod ν) E ≤ b := by
  rw [Measure.prod_apply m]
  exact (lintegral_mono (g := fun _ => b) h).trans (by simp)

abbrev iid (n : ℕ) := Measure.pi (fun _ : Fin n => μ)

theorem fiber [Nonempty A] {n : ℕ} (i : Fin n) (E : Set (Fin n → A)) (m : MeasurableSet E)
    (b : ENNReal) (h : ∀ z, μ {x | Function.update z i x ∈ E} ≤ b) : iid μ n E ≤ b := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => A) i).symm
    have mp : MeasurePreserving e (μ.prod (iid μ n)) (iid μ (n+1)) :=
      (measurePreserving_piFinSuccAbove (fun _ => μ) i).symm
    rw [← mp.measure_preimage m.nullMeasurableSet,← Measure.prod_swap,
      Measure.map_apply measurable_swap (mp.measurable m)]
    apply sections _ _ _ (measurable_swap (mp.measurable m))
    intro z
    let base := e (Classical.arbitrary A,z)
    refine (measure_mono ?_).trans (h base)
    intro x hx
    have eq : Function.update base i x = e (x,z) := by
      funext j
      cases j using Fin.succAboveCases i with
      | x => simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply]
      | p j => simp [base,e,MeasurableEquiv.piFinSuccAbove_symm_apply]
    change Function.update base i x ∈ E
    rw [eq]
    exact hx

end
end FormalProof4FHE.HasteBoots.WhirDynamicFiber
