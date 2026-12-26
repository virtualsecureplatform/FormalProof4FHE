module
public import FormalProof4FHE.TFHE.PBSMosaicPulse
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mosaic
open Double Triple.Dormant Fiber

theorem halves (n : ℕ) (f : ℕ → ℕ) :
    (∑ x : Fin (n+n), f x.val) =
    (∑ i ∈ Finset.range n, f (n-1-i)) + ∑ i ∈ Finset.range n, f (n+i) := by
  rw [Fin.sum_univ_eq_sum_range f,Finset.sum_range_add,←Finset.sum_range_reflect f]

theorem total : (∑ x : Z, (height x.val)^2) = 6868872576 := by
  let F := fun i => (height i)^2
  rw [halves 32768 F]
  have he (i : ℕ) (hi : i ∈ Finset.range 32768) :
      F (32768-1-i) = (2175-i)^2 ∧ F (32768+i) = (2176-i)^2 := by
    have hh := Finset.mem_range.mp hi
    unfold F height
    constructor <;> congr 1 <;> omega
  rw [Finset.sum_congr rfl (fun i hi => (he i hi).1),
    Finset.sum_congr rfl (fun i hi => (he i hi).2)]
  have hl := half 2175 (by decide)
  have hr := half 2176 (by decide)
  omega

theorem area : (∑ x : Z, pulse x ^ 2) = 6868872576 := by
  simp only [pulse,←Nat.cast_pow,←Nat.cast_sum,total,Nat.cast_ofNat]
end Circuit.Mosaic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
