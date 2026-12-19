module
public import FormalProof4FHE.TFHE.PBSSmoothDifference
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Smooth
open Double Triple.Dormant Fiber
variable {α : Type} [Fintype α]

/-- Auxiliary translation used only to compare finite sums. No offset
is drawn by the ciphertext evaluator. -/
def blur (f : α → Space) (p : α × Offset) := f p.1 + widen p.2

def density (f : α → Space) := weight (blur f)
def norm2 (f : α → Space) := 𝔼 y, density f y ^ 2

theorem norm_nonneg (f : α → Space) : 0 ≤ norm2 f :=
  Finset.expect_nonneg fun _ _ => sq_nonneg _

variable (s : Setup stock) (t : Twiddles) (r : RowWords) (i : Fin 2048)

def sample (R : RingTape) (u : Vector) := suffix (Layer.output s t r u i R)

set_option exponentiation.threshold 18000

theorem offset_bound (v : Vector) (e : Offset) :
    (𝔼 R, 𝔼 u, 𝔼 d, flag (sample s t r i R u + widen d = sample s t r i R v + widen e)) ≤
      1/(Fintype.card Offset:ℝ) * (1/2^6902) := by
  rw [Finset.expect_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Smooth.common_bound s t r i i v (fun j => (e j).val)) (by positivity))
  simp only [Finset.mul_expect]
  refine Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun R _ => ?_
  exact one_offset _ _ e

theorem average_bound :
    (𝔼 R, norm2 (sample s t r i R)) ≤ 2^16 := by
  simp only [norm2,density,second_moment]
  rw [← Finset.mul_expect]
  refine le_trans (b := (Fintype.card Space:ℝ) * (1/(Fintype.card Offset:ℝ) * (1/2^6902))) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.expect_comm]
    have swap (a : Vector × Offset) (R : RingTape) (b : Vector × Offset) :
        flag (blur (sample s t r i R) a = blur (sample s t r i R) b) =
        flag (blur (sample s t r i R) b = blur (sample s t r i R) a) := congrArg flag (propext eq_comm)
    apply Finset.expect_le Finset.univ_nonempty
    rintro ⟨v,e⟩ _
    refine le_trans ?_ (offset_bound s t r i v e)
    apply Finset.expect_le_expect
    intro R _
    rw [← Finset.univ_product_univ,Finset.expect_product]
    simp only [swap (v,e) R]
    exact le_rfl
  rw [←mul_assoc,← mul_div_assoc (Fintype.card Space:ℝ) 1 (Fintype.card Offset:ℝ),mul_one]
  exact (mul_le_mul_of_nonneg_right ratio (by positivity : (0:ℝ) ≤ 1/2^6902)).trans (by norm_num)
end Circuit.Smooth
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
