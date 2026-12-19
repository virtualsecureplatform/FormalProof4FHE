module
public import FormalProof4FHE.TFHE.PBSMixedBase
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mixed
open Triple.Dormant Circuit.Interior
set_option exponentiation.threshold 8192
open Merge (Frame Key)
variable (rows : RowLaws stock) (t : Twiddles) (z : Frame) (i : Bool) (d : ℕ)
  (q : Dyadic.Rate) (n : ℕ)
local notation "μ" => Merge.keys rows

def bill := 1/2^2075 + (1/2^237 + RMS.bill q n d)

theorem reference (hd : 42 ≤ d) (hn : n ≤ 222) :
    (𝔼 z, (μ).real (Set.ofPred (Merge.alert t z i d))) ≤ bill d q n := by
  have hh (z : Frame) :
      (μ).real (Set.ofPred (Merge.alert t z i d)) ≤
        (μ).real (Set.ofPred (Merge.silent t z)) + (1/2^237 + RMS.bill q n d) :=
    (measureReal_mono (fun a h => Renewal.locate t z i d hd a h)
      (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
        (add_le_add le_rfl (diagonal rows t z i d q n hn)))
  refine (Finset.expect_le_expect fun z _ => hh z).trans ?_
  rw [Finset.expect_add_distrib,Fintype.expect_const]
  exact add_le_add_left (Merge.quiet_keys rows t) _
end Circuit.Mixed
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
