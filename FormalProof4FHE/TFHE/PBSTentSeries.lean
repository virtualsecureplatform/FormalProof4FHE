module
public import FormalProof4FHE.TFHE.PBSTentHeight
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Tent
open Double Triple.Dormant Fiber Smooth Rectangle
open Slope (height)

def ties (n : ℕ) := ∑ i ∈ Finset.range (4^(n+1)), tie n i

theorem partial_sum (n m : ℕ) :
    3 * (∑ i ∈ Finset.range (m*4), height (n+1) i) + (∑ i ∈ Finset.range m, tie n i) =
      20 * (∑ i ∈ Finset.range m, height n i) +
       8 * (∑ i ∈ Finset.range m, height n (i+1:ℤ)) ∧
    3 * (∑ i ∈ Finset.range (m*4), tie (n+1) i) + 4 * (∑ i ∈ Finset.range m, tie n i) =
      2 * (∑ i ∈ Finset.range m, height n i) +
       2 * (∑ i ∈ Finset.range m, height n (i+1:ℤ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := totals n m
    simp only [Nat.succ_mul m 4,Finset.sum_range_succ _ (m*4+3),
      Finset.sum_range_succ _ (m*4+2),Finset.sum_range_succ _ (m*4+1),
      Finset.sum_range_succ _ (m*4),Finset.sum_range_succ _ m]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,mul_comm (m:ℤ) 4]
    omega

theorem recurrence (n : ℕ) :
    3 * Slope.total (n+1) + ties n = 28 * Slope.total n ∧
    3 * ties (n+1) + 4 * ties n = 4 * Slope.total n := by
  have he : height n (↑(4^(n+1):ℕ)) = height n (↑(0:ℕ)) := by
    apply Slope.congruent
    norm_num [Int.ModEq]
  have hs : (∑ i ∈ Finset.range (4^(n+1)), height n (i+1:ℤ)) = Slope.total n := by
    have ht := Finset.sum_range_succ' (fun i : ℕ => height n i) (4^(n+1))
    rw [Finset.sum_range_succ,he] at ht
    simp only [Nat.cast_add,Nat.cast_one,add_left_inj] at ht
    exact ht.symm
  have hh := partial_sum n (4^(n+1))
  rw [hs] at hh
  unfold Slope.total ties
  rw [pow_succ _ (n+1)]
  unfold Slope.total at hh
  omega

set_option maxRecDepth 4096 in
theorem exact_count : Slope.area 6 = 6378880 ∧ ties 6 = 800512 := by
  rw [Slope.area,Fin.sum_univ_eq_sum_range (fun i : ℕ => height 6 i)]
  change Slope.total 6 = 6378880 ∧ ties 6 = 800512
  have h₀ : Slope.total 0 = 10 ∧ ties 0 = 4 := by decide +kernel
  have h₁ := recurrence 0
  have h₂ := recurrence 1
  have h₃ := recurrence 2
  have h₄ := recurrence 3
  have h₅ := recurrence 4
  have h₆ := recurrence 5
  norm_num at h₁ h₂ h₃ h₄ h₅ h₆
  omega
end Circuit.Tent
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
