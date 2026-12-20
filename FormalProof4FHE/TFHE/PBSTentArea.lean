module
public import FormalProof4FHE.TFHE.PBSTentSeries
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Tent
open Double Triple.Dormant Fiber Smooth Rectangle
def centered (z : ℤ) := (z+2147483648)%4294967296-2147483648
def tri (n : ℕ) (z : ℤ) := n - z.natAbs

theorem tent_sum (b n : ℕ) (hb : b ≤ n) :
    2*(∑ i ∈ Finset.range n, (b-i)) = b*b+b := by
  have hs : (∑ i ∈ Finset.range b, (b-i)) = ∑ i ∈ Finset.range n, (b-i) := by
    refine Finset.sum_subset (Finset.range_mono hb) ?_
    intro i _ hi
    exact Nat.sub_eq_zero_of_le (Nat.le_of_not_lt (mt Finset.mem_range.mpr hi))
  rw [←hs]
  have ht : (∑ i ∈ Finset.range b, (b-i)) + ∑ i ∈ Finset.range b, i = b*b := by
    rw [←Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (g := fun _ => b) (fun i hi =>
      Nat.sub_add_cancel (Finset.mem_range.mp hi).le)]
    simp
  have he := Finset.sum_range_id_mul_two b
  have hx : b*(b-1)+b = b*b := by cases b with
    | zero => rfl
    | succ b => rw [Nat.add_sub_cancel];ring
  omega

theorem centered_sum (b : ℕ) (hb : b ≤ 2147483648) :
    (∑ x : Word, tri b (centered ((x.val:ℤ)-2147483648))) = b*b := by
  let n : ℕ := 2147483648
  let F (i : ℕ) := tri b (centered (i-2147483648))
  change (∑ x : Fin (n+n), F x.val) = _
  rw [Fin.sum_univ_eq_sum_range F,Finset.sum_range_add,←Finset.sum_range_reflect F]
  have he (i : ℕ) (hi : i ∈ Finset.range n) :
      F (n-1-i) = b-(i+1) ∧ F (n+i) = b-i := by
    have hh := Finset.mem_range.mp hi
    unfold F tri centered n at *
    omega
  rw [Finset.sum_congr rfl (fun i hi => (he i hi).1),
    Finset.sum_congr rfl (fun i hi => (he i hi).2)]
  have hx := Finset.sum_range_succ' (fun i => b-i) n
  rw [Finset.sum_range_succ,Nat.sub_eq_zero_of_le (show b ≤ n from hb)] at hx
  change (∑ i ∈ Finset.range n, (b-i)) + 0 = (∑ i ∈ Finset.range n, (b-(i+1))) + b at hx
  change (∑ i ∈ Finset.range n, (b-(i+1))) + (∑ i ∈ Finset.range n, (b-i)) = _
  have hs := tent_sum b n hb
  omega
end Circuit.Tent
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
