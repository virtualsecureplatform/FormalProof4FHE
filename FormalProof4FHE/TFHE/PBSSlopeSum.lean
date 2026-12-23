module
public import FormalProof4FHE.TFHE.PBSSlopePeriod
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slope
open Double Triple.Dormant Fiber Smooth Rectangle
theorem partial_sum (n m : ℕ) :
    3 * (∑ i ∈ Finset.range (m*4), height (n+1) i) ≤
      20 * (∑ i ∈ Finset.range m, height n i) +
       8 * (∑ i ∈ Finset.range m, height n (i+1:ℤ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := block n m
    rw [Nat.succ_mul m 4,Finset.sum_range_succ _ (m*4+3),Finset.sum_range_succ _ (m*4+2),
      Finset.sum_range_succ _ (m*4+1),Finset.sum_range_succ _ (m*4)]
    simp only [Finset.sum_range_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at h ⊢
    omega

def total (n : ℕ) := ∑ i ∈ Finset.range (4^(n+1)), height n i

theorem next (n : ℕ) : 3 * total (n+1) ≤ 28 * total n := by
  have he : height n (↑(4^(n+1):ℕ)) = height n (↑(0:ℕ)) := by
    apply congruent
    norm_num [Int.ModEq]
  have hs : (∑ i ∈ Finset.range (4^(n+1)), height n (i+1:ℤ)) = total n := by
    have ht := Finset.sum_range_succ' (fun i : ℕ => height n i) (4^(n+1))
    rw [Finset.sum_range_succ,he] at ht
    simp only [Nat.cast_add,Nat.cast_one,add_left_inj] at ht
    exact ht.symm
  have hh := partial_sum n (4^(n+1))
  rw [hs] at hh
  unfold total at *
  rw [pow_succ _ (n+1)]
  omega

theorem series (n : ℕ) : 3^n * total n ≤ 10 * 28^n := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [pow_succ,pow_succ,←mul_assoc 10,mul_assoc _ 3]
    refine (Nat.mul_le_mul_left _ (next n)).trans ?_
    rw [mul_left_comm,←mul_comm _ 28]
    exact Nat.mul_le_mul_right _ ih
end Circuit.Slope
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
