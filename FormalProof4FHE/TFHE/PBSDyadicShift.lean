module
public import FormalProof4FHE.TFHE.PBSDyadicGrid
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Dyadic
open Triple.Dormant Energy
/-- Log-moment cost after paying for the possible displacement of a
rounding discontinuity. All units except x are 32-bit word units. -/
def price (x h d : ℝ) :=
  x*(h/2 + 2*d) + x^2*(16384^2-h^2)/24

theorem shift (x h d : ℝ) (k : ℕ) (hp : h*((2^k:ℕ):ℝ) = 16384) :
    (𝔼 i : Fin (2^k), Real.exp (x*(h*i.val-8192+(h+2*d)))) ≤ Real.exp (price x h d) := by
  let n : ℝ := ((2^k:ℕ):ℝ)
  have hm (j : ℝ) : x*(h*j-8192+(h+2*d)) =
      x*(h/2+2*d) + (x*h)*(j-(n-1)/2) := by
    change h*n = 16384 at hp
    linarith only [congrArg (x * ·) hp]
  have hv : (x*h)^2 * (n^2-1)/24 = x^2*(16384^2-h^2)/24 := by
    rw [← show h*n = 16384 from hp]
    ring
  have H := centered (x*h) k
  change (𝔼 i : Fin (2^k), Real.exp ((x*h)*((i.val:ℝ)-(n-1)/2))) ≤
    Real.exp ((x*h)^2*(n^2-1)/24) at H
  rw [hv] at H
  simp only [hm,price,Real.exp_add,←Finset.mul_expect]
  exact mul_le_mul_of_nonneg_left H (Real.exp_pos _).le

theorem perm {A : Type} [Fintype A] [Nonempty A] (x h d : ℝ) (k : ℕ)
    (hp : h*((2^k:ℕ):ℝ) = 16384) (p : A ≃ Fin (2^k)) :
    (𝔼 i, Real.exp (x*(h*(p i).val-8192+(h+2*d)))) ≤ Real.exp (price x h d) := by
  rw [Fintype.expect_equiv p _ (fun i => Real.exp (x*(h*i.val-8192+(h+2*d)))) (fun _ => rfl)]
  exact shift x h d k hp
end Circuit.Dyadic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
