module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionExposureGuess

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionExposureAvg
open InputIndexedOracle MeasureTheory
open WhirMultiRead (Tape)
open WhirMultiObserve (Seen branch)
open WhirDynamicScript (Salt Slot Bank Reply coins banks dist)
open WhirDynamicGame (Realization)
open WhirDynamicFiber (iid)
open WhirPooledAverage (mean)
open scoped Classical
noncomputable section

variable {n : ℕ}

open WhirNativeFractionActivationGame (Schedule Outcome Hazard View assess scan alert alarm)
variable (u : World) (z : Realization n) (i : Fin n)

open WhirNativeFractionExposureProbes (probes measured)
open WhirNativeFractionExposureGuess (chargedGuess)
open WhirNativeFractionActivationVisible (visible)
variable (g : Schedule n) (w : ℕ)

theorem slotProbe :
    dist {v | scan u (Function.update z i v) i g w = .guessed} ≤
      mean dist (fun v => probes u (Function.update z i v) i g w) * (1 / 2^256) := by
  have m : Seen (fun v => scan u (Function.update z i v) i g w) :=
    visible i measurable_const (by fun_prop) g w
  have md : Measurable (fun v => (probes u (Function.update z i v) i g w : ENNReal)) :=
    (measurable_of_countable (fun a : ℕ => (a : ENNReal))).comp
      ((measured u i g w).comp (by fun_prop))
  unfold WhirDynamicScript.dist mean
  rw [Measure.prod_apply_symm (m .guessed),← lintegral_mul_const _ md,
      lintegral_prod_symm _ ((md.mul_const _).aemeasurable)]
  apply lintegral_mono
  intro B
  let E := {r | scan u (Function.update z i (r,B)) i g w = .guessed}
  have avg : coins E = ∫⁻ _ : Salt, coins E ∂coins := by simp
  refine avg.le.trans (lintegral_mono ?_)
  intro s
  exact (chargedGuess u z i B s g w).trans (by dsimp only; rw [← mul_div_assoc,mul_one])

theorem targeted :
    iid dist n {z | scan u z i g w = .guessed} ≤
      mean (iid dist n) (fun z => probes u z i g w) * (1 / 2^256) :=
  WhirPooledFiber.fiber dist i _ _ (visible i measurable_const measurable_id g w .guessed)
    (measured u i g w) _ (fun z => slotProbe u z i g w)

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionExposureAvg
