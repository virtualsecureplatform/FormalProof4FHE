module
public import FormalProof4FHE.HasteBoots.HayateJointQueryPrepare

@[expose] public section
/-! Countable finite-prefix tests may vary with the truncation point. Their lower limit gives a measurable majorant for events covered by all sufficiently long prefixes. -/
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

structure Estimates where
  test : ℕ → Setup → World → ℝ
  total : Setup → World → ℝ
  nonneg : ∀ n a w, 0 ≤ test n a w
  le : ∀ n a w, test n a w ≤ total a w
  measured : ∀ n a, Measurable (test n a)
  integrable : ∀ a, Integrable (total a) law

namespace Estimates
variable (e : Estimates)

def lower (n : ℕ) (a : Setup) (w : World) := ⨅ j : ℕ, e.test (n+j) a w
def value (a : Setup) (w : World) := ⨆ n, e.lower n a w

theorem lower_le (a : Setup) (w : World) {n j : ℕ} (le : n ≤ j) : e.lower n a w ≤ e.test j a w := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
  exact ciInf_le ⟨0,by rintro _ ⟨_,rfl⟩;apply e.nonneg⟩ r

theorem pos (n : ℕ) (a : Setup) (w : World) : 0 ≤ e.lower n a w :=
  le_ciInf fun _ => e.nonneg ..

theorem mono (a : Setup) (w : World) : Monotone (fun n => e.lower n a w) := by
  intro m n mn
  exact le_ciInf fun j => e.lower_le a w (mn.trans (Nat.le_add_right n j))

theorem dom (n : ℕ) (a : Setup) (w : World) : e.lower n a w ≤ e.total a w :=
  (e.lower_le a w (le_refl n)).trans (e.le ..)

theorem bounded (a : Setup) (w : World) : BddAbove (Set.range fun n => e.lower n a w) :=
  ⟨e.total a w,by rintro _ ⟨_,rfl⟩;apply e.dom⟩

theorem eventually (a : Setup) (w : World) {x : ℝ}
    (h : ∀ᶠ n in atTop, x ≤ e.test n a w) : x ≤ e.value a w := by
  obtain ⟨k,more⟩ := eventually_atTop.1 h
  exact le_trans (le_ciInf fun j => more (k+j) (Nat.le_add_right k j)) (le_ciSup (e.bounded a w) k)

end Estimates

end PrefixLimit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
