module
public import FormalProof4FHE.TFHE.PBSMarginWord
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
def size (b : Row stock → Poly) := ∑ r, ∑ j, (b r j:ℝ)^2

variable (z : Row stock → Poly)

def columnAt (W : Block) : Row stock → Poly := fun r j =>
  Fourier.signed ((W r j).val + z r j)

def charge (W : Block) := ∑ r, ∑ j, term (z r j) (W r j)

theorem charge_eq (W : Block) : charge z W = q * (size (columnAt z W)/2^62) := by
  simp only [charge,term,columnAt,size,← Finset.mul_sum,← Finset.sum_div]

theorem rows :
    (𝔼 W, Real.exp (charge z W)) ≤ Real.exp (6144*cost) := by
  have hj (r : Row stock) :
      (𝔼 w : Index → Word, Real.exp (∑ j, term (z r j) (w j))) ≤
        Real.exp (Fintype.card Index * cost) :=
    exp_product (ι := Index) (α := Word) (fun j => term (z r j)) (fun j => mean _)
  refine (exp_product (ι := Row stock) (α := Index → Word) (fun r w => ∑ j, term (z r j) (w j)) hj).trans_eq ?_
  rw [show Fintype.card (Row stock) = 6 by norm_num [Row,stock,tfhepp],
    show Fintype.card Index = 1024 from Fintype.card_fin _]
  push_cast
  ring_nf

def large (W : Block) := 2496 * 2^62 < size (columnAt z W)

theorem rare : (𝔼 W, flag (large z W)) ≤ 1/2^92 := by
  apply exp_tail _ (b := q * 2496) (rows z)
  · intro W h
    rw [charge_eq]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr (le_of_lt h)) (by norm_num [q])
  norm_num [cost,q]
  linarith only [Real.log_two_lt_d9]
end Circuit.Margin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
