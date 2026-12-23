module
public import FormalProof4FHE.TFHE.PBSRenewalStep
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Renewal
open Triple.Dormant Energy
open Merge (Frame)
variable (rows : RowLaws stock) (t : Twiddles) (z w : Frame) (i j : Bool) (d : ℕ)
  (q : Dyadic.Rate) (n : ℕ)
local notation "μ" => Merge.keys rows

theorem base (hn : n ≤ 1003) :
    (μ).real (Set.ofPred (missed t z w i j d)) ≤
      Interior.risk rows t z w i j 42 + Dyadic.bill q n d :=
  (measureReal_mono (fun a h => separation t z w i j d a h)
    (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (rotation rows t z w i j d q n hn)))

theorem pair (hn : n ≤ 1003) :
    (μ).real (Set.ofPred (missed t z w i j d)) ≤ 1081/2^200 + Dyadic.bill q n d :=
  (base rows t z w i j d q n hn).trans
    (add_le_add (Interior.address rows t z w i j) le_rfl)

theorem diagonal (hn : n ≤ 1003) :
    (μ).real (Set.ofPred (missed t z z i i d)) ≤ 545/2^200 + Dyadic.bill q n d :=
  (base rows t z z i i d q n hn).trans
    (add_le_add (Interior.repeated rows t z i) le_rfl)
end Circuit.Renewal
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
