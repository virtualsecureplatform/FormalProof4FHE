module
public import FormalProof4FHE.TFHE.PBSMixedReference
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mixed
open Triple.Dormant Circuit.Interior
open Merge (Frame Key)
set_option exponentiation.threshold 8192
variable (rows : RowLaws stock) (t : Twiddles) (i j : Bool) (d : ℕ)
  (q : Dyadic.Rate) (n : ℕ)
local notation "μ" => Merge.keys rows

def combinedRisk := 1/2^2075 + (1/2^236 + RMS.bill q n d)

theorem one_side (w : Frame) (hn : n ≤ 222) :
    (𝔼 z, (μ).real (Set.ofPred (Paired.reject t i j d (z,w)))) ≤ combinedRisk d q n := by
  have hh (z) :
      (μ).real (Set.ofPred (Paired.reject t i j d (z,w))) ≤
        (μ).real (Set.ofPred (Paired.silent t z w)) + (1/2^236 + RMS.bill q n d) :=
    (measureReal_mono (fun a h => Paired.classify t i j d (z,w) a h)
      (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
        (add_le_add le_rfl (Mixed.pair rows t z w i j d q n hn)))
  refine (Finset.expect_le_expect fun z _ => hh z).trans ?_
  rw [Finset.expect_add_distrib,Fintype.expect_const]
  exact add_le_add_left (Paired.quiet_keys rows t w) _

theorem pair_reference (hn : n ≤ 222) :
    (𝔼 p, (μ).real (Set.ofPred (Paired.reject t i j d p))) ≤ combinedRisk d q n := by
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun w _ => one_side rows t i j d q n w hn

theorem self_reference (hn : n ≤ 222) :
    (𝔼 z, (μ).real (Set.ofPred (Paired.reject t i i d (z,z)))) ≤ combinedRisk d q n := by
  have hh (z) :
      (μ).real (Set.ofPred (Paired.reject t i i d (z,z))) ≤
        (μ).real (Set.ofPred (Merge.silent t z)) + (1/2^236 + RMS.bill q n d) :=
    (measureReal_mono (fun a h => Paired.classify t i i d (z,z) a h)
      (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
        (add_le_add le_rfl (Mixed.pair rows t z z i i d q n hn)))
  refine (Finset.expect_le_expect fun z _ => hh z).trans ?_
  rw [Finset.expect_add_distrib,Fintype.expect_const]
  exact add_le_add_left (Merge.quiet_keys rows t) _
end Circuit.Mixed
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
