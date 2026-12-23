module
public import FormalProof4FHE.TFHE.PBSFoldedScale
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Folded
open Double Triple.Dormant Fiber Smooth
variable {α : Type} [Fintype α]

/-- Auxiliary translation used only to compare finite sums. No offset
is drawn by the ciphertext evaluator. -/
def blur (f : α → Space) (p : α × Noise) := f p.1 + spread p.2

def density (f : α → Space) := weight (blur f)
def norm2 (f : α → Space) := 𝔼 y, density f y ^ 2

theorem norm_nonneg (f : α → Space) : 0 ≤ norm2 f :=
  Finset.expect_nonneg fun _ _ => sq_nonneg _

variable (s : Setup stock) (t : Twiddles) (r : RowWords) (i : Fin 2048)

def sample (b : Bool) (R : RingTape) (u : Vector) := scale b (Smooth.sample s t r i R u)

variable (b : Bool)

set_option exponentiation.threshold 18000

theorem offset_bound (v : Vector) (e : Noise) :
    (𝔼 R, 𝔼 u, 𝔼 d, flag (sample s t r i b R u + spread d = sample s t r i b R v + spread e)) ≤
      1/(Fintype.card Noise:ℝ) * rate := by
  rw [Finset.expect_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (common s t r b i i v (fun j => (e j).val)) (by positivity))
  simp only [Finset.mul_expect]
  refine Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun R _ => ?_
  exact one_offset b _ _ e

theorem average_bound :
    (𝔼 R, norm2 (sample s t r i b R)) ≤ (Fintype.card Space:ℝ) * (1/(Fintype.card Noise:ℝ) * rate) := by
  simp only [norm2,density,second_moment]
  rw [← Finset.mul_expect]
  refine le_trans (b := (Fintype.card Space:ℝ) * (1/(Fintype.card Noise:ℝ) * rate)) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.expect_comm]
    have swap (a : Vector × Noise) (R : RingTape) (d : Vector × Noise) :
        flag (blur (sample s t r i b R) a = blur (sample s t r i b R) d) =
        flag (blur (sample s t r i b R) d = blur (sample s t r i b R) a) := congrArg flag (propext eq_comm)
    apply Finset.expect_le Finset.univ_nonempty
    rintro ⟨v,e⟩ _
    refine le_trans ?_ (offset_bound s t r i b v e)
    apply Finset.expect_le_expect
    intro R _
    rw [← Finset.univ_product_univ,Finset.expect_product]
    simp only [swap (v,e) R]
    exact le_rfl
  exact le_rfl
end Circuit.Folded
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
