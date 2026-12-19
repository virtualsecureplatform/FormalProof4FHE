module
public import FormalProof4FHE.TFHE.PBSAddressField
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Address
open Triple.Dormant
def bias (k : BinaryKey) : ℝ := (315 - (lowWeight k:ℝ))*5/256

theorem centered (k : BinaryKey) (v : LowFields) :
    5*signedSum k v/8 = (∑ i, (scaled (k i) (v i):ℝ)/512) + bias k := by
  simp only [bias,scaled,signedSum,cost,lowWeight]
  push_cast
  simp only [← Finset.sum_div,← Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    show stock.n = 630 by rfl,nsmul_eq_mul,Nat.cast_ofNat]
  rw [sum_abs,Nat.cast_sum]
  ring

theorem positive_moment (k : BinaryKey) :
    (𝔼 v, Real.exp (5*signedSum k v / 8)) ≤ Real.exp (630*charge + bias k) := by
  have hm := exp_product (fun i j => (scaled (k i) j:ℝ)/512) (fun _ => single _)
  rw [show Fintype.card RoundIdx = 630 from Fintype.card_fin _,Nat.cast_ofNat] at hm
  simp only [centered,Real.exp_add,← Finset.expect_mul]
  exact mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le

def flip (k : BinaryKey) : BinaryKey := fun i => !(k i)
theorem opposite (k : BinaryKey) (v : LowFields) : signedSum (flip k) v = -signedSum k v := by
  rw [signedSum,signedSum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : k i <;> simp [flip,h,cost,z] <;> ring

theorem flip_bias (k : BinaryKey) : bias (flip k) = -bias k := by
  have he : lowWeight (flip k) + lowWeight k = 630 := by
    unfold lowWeight
    rw [← Finset.sum_add_distrib]
    have ht (i : RoundIdx) : (selector (flip k i)).natAbs + (selector (k i)).natAbs = 1 := by
      unfold flip
      cases k i <;> decide
    simp only [ht,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    rfl
  unfold bias
  have hf : (lowWeight (flip k):ℝ) + lowWeight k = 630 := by exact_mod_cast he
  linarith

theorem negative_moment (k : BinaryKey) :
    (𝔼 v, Real.exp (5*(-signedSum k v) / 8)) ≤ Real.exp (630*charge - bias k) := by
  simpa only [opposite,flip_bias,sub_eq_add_neg] using positive_moment (flip k)
end Circuit.Address
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
