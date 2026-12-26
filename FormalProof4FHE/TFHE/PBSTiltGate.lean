module
public import FormalProof4FHE.TFHE.PBSTiltRotation
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Tilt
open Triple.Dormant Energy

open Circuit
variable (d : ℕ) (s : Setup stock) (t : Twiddles) (a b : Tree) (i j : Bool)
  (rows : RowLaws stock) (reuse : Bool)
local notation "B" => second reuse a b

def cost (d : ℕ) (s : Setup stock) (z : ℝ) :=
  z + 511*(2*Real.exp (charge s-threshold d) + 9/2^63)

theorem cost_nonneg {z : ℝ} (h : 0 ≤ z) : 0 ≤ cost d s z := by unfold cost; positivity

theorem measured_bound (ha : ActiveKey s) :
    (law rows).real (Set.ofPred (Branch.measured s t a b i j reuse d)) ≤ cost d s (48/2^50) :=
  (measureReal_union_le _ _).trans (add_le_add
    (FourStep.address_bound s t a b rows reuse)
    (rotation_bound d s t a B i j rows ha))

theorem local_bound (hk : FitsKey joint s) (ha : ActiveKey s) :
    (law rows).real (Set.ofPred (FourStep.paid s t a b i j reuse d)) ≤ cost d s (48/2^50) :=
  (measureReal_mono fun w h => FourStep.classify s t a b i j reuse _ hk w h).trans
    (measured_bound d s t a b i j rows reuse ha)

theorem unit_bound (hk : FitsKey joint s) (ha : ActiveKey s) :
    (law rows).real (Set.ofPred (Aggregate.paid s t a b i j reuse d)) ≤ cost d s (322/2^54) := by
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add
    (Coupled.address_bound s t a b rows reuse)
    (small_bound d s t a B i j rows ha)))
  exact fun w h => Coupled.classify s t a b i j reuse w.1 w.2.2 w.2.1 d hk h.1 h.2

end Tilt
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
