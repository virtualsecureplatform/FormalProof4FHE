module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionSaltUniform

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionSaltLaw
open InputIndexedOracle MeasureTheory
open WhirDynamicScript (Salt Slot Reply coins)
open WhirDynamicFiber (iid)
open WhirDynamicSecurity (experiment)
open WhirConcreteV13ClassicalDomain (Raw session)
open WhirMultiObserve (Seen)
open WhirNativeFractionActivationGame (Schedule)
open scoped Classical
noncomputable section

variable {n : ℕ} (fit : n ≤ 2^64) (x : Raw n)
    (free : Fin n → Prop) (g : Schedule n)

open WhirNativeFractionSaltUniform (invariant shuffle)

variable (e : World → Equiv.Perm (Fin n → Salt)) (ok : ∀ a, Seen (fun w => e w a))

theorem preserves :
    MeasurePreserving (shuffle e ok) (experiment n) (experiment n) := by
  refine ⟨(shuffle e ok).measurable,?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (shuffle e ok).measurable hs]
  unfold experiment
  rw [Measure.prod_apply_symm ((shuffle e ok).measurable hs),Measure.prod_apply_symm hs]
  congr 1
  funext w
  have test : MeasurableSet ((fun a => (a,w)) ⁻¹' s) :=
    (measurable_id.prodMk measurable_const) hs
  exact (invariant (e w)).measure_preimage test.nullMeasurableSet

/-- Transfer even for a failure event defined using arbitrary
continuations, with no measurability assumption on the event. -/
theorem transfer (A B : Set (Raw n)) (h : ∀ x, x ∉ A → shuffle e ok x ∉ B) :
    experiment n B ≤ experiment n A := by
  rw [← (preserves e ok).measure_preimage_emb (shuffle e ok).measurableEmbedding B]
  exact measure_mono (fun x hx => Classical.byContradiction fun no => h x no hx)

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionSaltLaw
