module
public import FormalProof4FHE.TFHE.PBSMarginRef
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Margin
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
open Merge (Frame)
set_option exponentiation.threshold 8192
variable {d : ℕ} {c : ℝ} (L : Limit d c) (laws : RowLaws stock)
  (t : Twiddles) (i j : Bool)
local notation "μ" => Merge.keys laws
include L

theorem one_side (w : Frame) :
    (𝔼 z, (μ).real (Set.ofPred (Paired.reject t i j d (z,w)))) ≤
      1/2^2075 + (1/2^236 + c) := by
  refine (Finset.expect_le_expect fun z _ => fixed_pair L laws t z w i j).trans ?_
  rw [Finset.expect_add_distrib,Fintype.expect_const]
  exact add_le_add_left (Paired.quiet_keys laws t w) _

theorem pair_reference :
    (𝔼 p, (μ).real (Set.ofPred (Paired.reject t i j d p))) ≤
      1/2^2075 + (1/2^236 + c) := by
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun w _ => one_side L laws t i j w

theorem self_reference :
    (𝔼 z, (μ).real (Set.ofPred (Paired.reject t i i d (z,z)))) ≤
      1/2^2075 + (1/2^236 + c) := by
  refine (Finset.expect_le_expect fun z _ => fixed_pair L laws t z z i i).trans ?_
  rw [Finset.expect_add_distrib,Fintype.expect_const]
  exact add_le_add_left (Merge.quiet_keys laws t) _
end Circuit.Margin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
