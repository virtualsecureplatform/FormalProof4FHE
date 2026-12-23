module
public import FormalProof4FHE.TFHE.PBSSpectralPair
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Spectral
open Triple.Dormant
variable (f : Arithmetic) (a b : Row stock → Poly)

def factor : ℝ := 1024 * ((1+eps)^3 * (1+12*u) - 1)
def allowance : ℝ := factor * total a b + 1/2

theorem factor_bounds : 0 ≤ factor ∧ factor ≤ 3232/10^14 := by
  norm_num [factor,eps,transformError,growth,stageTol,u]

theorem allowance_nonneg : 0 ≤ allowance a b :=
  add_nonneg (mul_nonneg factor_bounds.1 (total_nonneg _ _)) (by norm_num)

theorem expanded :
    mass (expand (f.batch a b) - dotFD (spectrumOf f ∘ a) (spectrumOf f ∘ b)) ≤
      12*u * (1024^2 * total a b * (1+eps)^2) := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun k _ => Precise.expanded f a b k)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (product_sum f a b) (by norm_num [u])

theorem mixed :
    mass (expand (f.batch a b)) ≤ 1024^2 * total a b * (1+eps)^2 * (1+12*u) ∧
    mass (expand (f.batch a b) - dotFD (transform ∘ a) (transform ∘ b)) ≤
      1024^2 * total a b * ((1+eps)^2 * (1+12*u) - 1) := by
  constructor
  · exact ((mass_sub _ _).trans (add_le_add (expanded f a b)
      ((dot_mass _ _).trans (product_sum f a b)))).trans_eq (by ring)
  have h := mass_sub (expand (f.batch a b) - dotFD (transform ∘ a) (transform ∘ b))
    (dotFD (spectrumOf f ∘ a) (spectrumOf f ∘ b) - dotFD (transform ∘ a) (transform ∘ b))
  rw [sub_sub_sub_cancel_right] at h
  exact (h.trans (add_le_add (expanded f a b) (dot_error f a b))).trans_eq (by ring)
end Circuit.Spectral
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
