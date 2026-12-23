module
public import FormalProof4FHE.TFHE.PBSFringeBalance
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fringe
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
theorem weight (x d : ℕ) (hd : 0 < d) (hx : d ≤ x) :
    x+d-1 ≤ 2*(d * 2^((x-d)/2)) := by
  have hu : (x-d)/2 + 1 ≤ 2^((x-d)/2) := Nat.lt_two_pow_self
  have hv := Nat.mul_le_mul_left d hu
  have hh := Nat.mul_le_mul_right ((x-d)/2) hd
  rw [mul_add,mul_one] at hv
  nlinarith only [hv,hh,hd,show x ≤ 2*((x-d)/2) + d + 1 by omega,
    show x+d-1 + 1 = x+d by omega]

theorem spend (x d : ℕ) (hd : 0 < d) (hx : d ≤ x) :
    ∃ j : ℕ, j ≤ 4 ∧ 512*(d*2^((x-d)/2) + 2^(3*j)) ≤
      d*2^((x-d)/2)*tariff (x+d)*2^(1+2*j) := by
  obtain ⟨j,hj,hh⟩ := choose_digit (show 2 ≤ x+d by omega)
  refine ⟨j,hj,?_⟩
  let M := d*2^((x-d)/2)
  have hw := Nat.mul_le_mul_left (512*2^(3*j)) (weight x d hd hx)
  have hv := Nat.mul_le_mul_right M hh
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < x+d-1)
  unfold M at hv
  nlinarith only [hw,hv]
end Circuit.Fringe
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
