module
public import FormalProof4FHE.HasteBoots.HayateJointLimitIntegral

@[expose] public section
/-! A uniform upper bound on the setup average survives the finite-prefix limit without an additional probability loss. -/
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

theorem average :
    Tendsto (fun n => mean fun a => ∫ w, e.lower n a w ∂law) atTop
      (𝓝 (mean fun a => ∫ w, e.value a w ∂law)) := by
  have lim := tendsto_finsetSum (f := fun a n => ∫ w, e.lower n a w ∂law)
    (a := fun a => ∫ w, e.value a w ∂law) univ (fun a _ => e.tendsto a)
  exact lim.div_const _

theorem bound {c : ℝ} (h : ∀ n, (mean fun a => ∫ w, e.test n a w ∂law) ≤ c) :
    (mean fun a => ∫ w, e.value a w ∂law) ≤ c := by
  refine le_of_tendsto e.average (Eventually.of_forall fun n => le_trans ?_ (h n))
  exact HayateAverage.mono fun a => integral_mono (e.lower_integrable n a)
    (e.test_integrable n a) (fun w => e.lower_le a w le_rfl)

end Estimates

end PrefixLimit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
