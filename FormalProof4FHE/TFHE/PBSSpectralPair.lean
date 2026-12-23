module
public import FormalProof4FHE.TFHE.PBSSpectralRMS
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Spectral
open Triple.Dormant
abbrev spectrumOf (f : Arithmetic) (a : Poly) := expand (f.encode a)

theorem product (f : Arithmetic) (a b : Poly) :
    (∑ k, ‖spectrumOf f a k * spectrumOf f b k - transform a k * transform b k‖) ≤
      1024^2 * (rms a * rms b) * ((1+eps)^2-1) := by
  let x := spectrumOf f a
  let y := spectrumOf f b
  calc
    _ ≤ ∑ k, (‖(x - transform a) k‖ * ‖y k‖ +
        ‖transform a k‖ * ‖(y - transform b) k‖) := by
      apply Finset.sum_le_sum
      intro k _
      have h : x k * y k - transform a k * transform b k =
          (x - transform a) k * y k + transform a k * (y - transform b) k := by
        simp only [Pi.sub_apply]
        ring
      change ‖x k * y k - _‖ ≤ _
      rw [h, ← norm_mul, ← norm_mul]
      exact norm_add_le _ _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact (add_le_add ((forward f a).pair (energy f b))
        ((spectrum a).pair (forward f b))).trans_eq (by ring)

variable {ι : Type} [Fintype ι] (f : Arithmetic) (a b : ι → Poly)
def total : ℝ := ∑ i, rms (a i) * rms (b i)

theorem total_nonneg : 0 ≤ total a b :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (nonneg _) (nonneg _)

theorem product_sum :
    (∑ k, products (spectrumOf f ∘ a) (spectrumOf f ∘ b) k) ≤ 1024^2 * total a b * (1+eps)^2 := by
  unfold products total
  rw [Finset.sum_comm,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => ((energy f (a i)).pair (energy f (b i))).trans_eq (by ring)

theorem dot_error :
    mass (dotFD (spectrumOf f ∘ a) (spectrumOf f ∘ b) - dotFD (transform ∘ a) (transform ∘ b)) ≤
      1024^2 * total a b * ((1+eps)^2-1) := by
  unfold mass
  simp only [Pi.sub_apply, dotFD, Function.comp_apply, ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum (s := Finset.univ) fun k _ =>
    norm_sum_le Finset.univ (fun i => spectrumOf f (a i) k * spectrumOf f (b i) k -
      transform (a i) k * transform (b i) k)).trans ?_
  rw [Finset.sum_comm,total,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => product f (a i) (b i)
end Circuit.Spectral
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
