module
public import FormalProof4FHE.HasteBoots.HayateJointLimitInf

@[expose] public section
/-! The total prover mass dominates every prefix test. Apply dominated convergence to their increasing lower bounds. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign (Setup)
open InputIndexedOracle (World law)
open HayateAverage (mean)
open MeasureTheory Filter Topology
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

namespace PrefixLimit

namespace Estimates
variable (e : Estimates)

theorem lower_meas (n : ℕ) (a : Setup) : Measurable (e.lower n a) :=
  Measurable.iInf fun j => e.measured (n+j) a

theorem value_meas (a : Setup) : Measurable (e.value a) :=
  Measurable.iSup fun n => e.lower_meas n a

theorem lower_norm (n : ℕ) (a : Setup) (w : World) : ‖e.lower n a w‖ ≤ e.total a w := by
  rw [Real.norm_of_nonneg (e.pos n a w)]
  exact e.dom ..

theorem value_integrable (a : Setup) : Integrable (e.value a) law := by
  apply (e.integrable a).mono' (e.value_meas a).aestronglyMeasurable
  refine Eventually.of_forall fun w => ?_
  have pos : 0 ≤ e.value a w := (e.pos 0 a w).trans (le_ciSup (e.bounded a w) 0)
  rw [Real.norm_of_nonneg pos]
  exact ciSup_le fun n => e.dom n a w

theorem lower_integrable (n : ℕ) (a : Setup) : Integrable (e.lower n a) law :=
  (e.integrable a).mono' (e.lower_meas n a).aestronglyMeasurable
    (Eventually.of_forall (e.lower_norm n a))

theorem tendsto (a : Setup) :
    Tendsto (fun n => ∫ w, e.lower n a w ∂law) atTop (𝓝 (∫ w, e.value a w ∂law)) :=
  tendsto_integral_of_dominated_convergence (e.total a)
    (fun n => (e.lower_meas n a).aestronglyMeasurable) (e.integrable a)
    (fun n => Eventually.of_forall (e.lower_norm n a))
    (Eventually.of_forall fun w => tendsto_atTop_ciSup (e.mono a w) (e.bounded a w))

theorem test_integrable (n : ℕ) (a : Setup) : Integrable (e.test n a) law := by
  apply (e.integrable a).mono' (e.measured n a).aestronglyMeasurable
  refine Eventually.of_forall fun w => ?_
  rw [Real.norm_of_nonneg (e.nonneg n a w)]
  exact e.le ..

end Estimates

end PrefixLimit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
