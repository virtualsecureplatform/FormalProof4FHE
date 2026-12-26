module
public import FormalProof4FHE.TFHE.PBSParallelOrder
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parallel
open Double Triple.Dormant Fiber Minor TwoStep
set_option exponentiation.threshold 20000
open Merge (Key Frame follow advanceState representative)
open Stride (floor4 coarse)
variable (t : Twiddles) (k : Secret) (r : RowWords)
variable (R : RingTape) (x y : Cipher) (W : SwitchMasks)
local notation "S" => secret k
open Basin (Bins price)
variable (a b : Frame)

theorem parity :
    (𝔼 a, 𝔼 A, flag (multiple (follow t a k A r) (follow t b k A r))) ≤ 1/2^918 := by
  rw [←Finset.univ_product_univ,Finset.expect_product]
  refine Finset.expect_le Finset.univ_nonempty fun i _ => ?_
  refine le_trans ?_ (Basin.parity S t r i b.1 (representative b.2))
  refine Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun A _ =>
    monoFlag fun h => ⟨0,?_⟩
  exact (Coincide.cases_of_no_single _ _ (Minor.shared _ _ h)).1

/-- Includes inactive rows and the frame exclusions, over both the key
masks and a uniformly counted starting frame. -/
theorem lost :
    (𝔼 A, 𝔼 a, flag (¬retained t k r A a)) ≤ 1/2^1238 := by
  have hu := Finset.expect_le Finset.univ_nonempty (fun b _ => unclean t k r b)
  rw [Finset.expect_comm] at hu
  refine le_trans ?_ ((add_le_add (Merge.idle t k r) hu).trans (by norm_num))
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro A _
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun a _ => flag_union fun h =>
    or_iff_not_imp_left.mpr fun ha => fun hc => h ⟨not_not.mp ha,hc⟩
end Circuit.Parallel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
