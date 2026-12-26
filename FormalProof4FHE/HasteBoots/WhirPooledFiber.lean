module
public import FormalProof4FHE.HasteBoots.WhirPooledAverage

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPooledFiber

open MeasureTheory
open WhirDynamicFiber (iid)
open WhirPooledAverage (mean sections)
noncomputable section

variable {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
theorem affine [Nonempty A] {n : ℕ} (i : Fin n) (E : Set (Fin n → A))
    (D : (Fin n → A) → ℕ) (m : MeasurableSet E) (md : Measurable D)
    (b r : ENNReal) (h : ∀ z, μ {x | Function.update z i x ∈ E} ≤
      b + mean μ (fun x => D (Function.update z i x)) * r) :
    iid μ n E ≤ b + mean (iid μ n) D * r := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => A) i).symm
    have mp : MeasurePreserving (e ∘ Prod.swap) ((iid μ n).prod μ) (iid μ (n+1)) :=
      (measurePreserving_piFinSuccAbove (fun _ => μ) i).symm.comp
        (Measure.measurePreserving_swap)
    have same : mean (iid μ (n+1)) D =
        mean ((iid μ n).prod μ) (D ∘ (e ∘ Prod.swap)) := by
      unfold mean
      rw [← mp.map_eq,lintegral_map (by fun_prop) mp.measurable]
      rfl
    rw [← mp.measure_preimage m.nullMeasurableSet,same]
    apply sections _ _ _ _ (mp.measurable m) (md.comp mp.measurable)
    intro z
    let base := e (Classical.arbitrary A,z)
    have eq : ∀ x, Function.update base i x = e (x,z) := by
      intro x
      funext j
      cases j using Fin.succAboveCases i with
      | x => simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply]
      | p j => simp [base,e,MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hz := h base
    simp only [eq] at hz
    exact hz

theorem fiber [Nonempty A] {n : ℕ} (i : Fin n) (E : Set (Fin n → A))
    (D : (Fin n → A) → ℕ) (m : MeasurableSet E) (md : Measurable D)
    (r : ENNReal) (h : ∀ z, μ {x | Function.update z i x ∈ E} ≤
      mean μ (fun x => D (Function.update z i x)) * r) :
    iid μ n E ≤ mean (iid μ n) D * r := by
  simpa using affine μ i E D m md 0 r (fun z => by simpa using h z)

end
end FormalProof4FHE.HasteBoots.WhirPooledFiber
