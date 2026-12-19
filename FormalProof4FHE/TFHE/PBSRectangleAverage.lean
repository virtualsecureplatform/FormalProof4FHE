module
public import FormalProof4FHE.TFHE.PBSRectangleLoop
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rectangle
open Double Triple.Dormant Fiber Smooth
variable {α β ρ : Type} [Fintype α] [Fintype β] [Fintype ρ]
def Light (F : RingTape → α → Space) := (𝔼 R, norm2 (F R)) ≤ 2^16

variable (F : RingTape → α → Space) (G : RingTape → β → Space)

set_option exponentiation.threshold 4096

/-- The target may depend on the same ring table as the two equal operands. -/
theorem loop_fixed (hf : Light F) (m : RingTape → Marks) :
    (𝔼 R, 𝔼 u, flag (label (F R u) (F R u) = m R)) ≤ 1/2^1326 := by
  let P := fun R u => label (F R u) (F R u) = m R
  let Q := fun R x => ∃ s, strip (center (m R) s) x x
  have he (R u) (h : P R u) (d) : Q R (F R u + widen d) := by
    obtain ⟨s,hs⟩ := signs _ _ h
    exact ⟨s,in_strip _ _ _ _ _ hs⟩
  apply le_of_sq_le_sq _ (by positivity)
  refine (transfer_sq F P Q he (fun R => all_signs (m R))).trans ?_
  exact (mul_le_mul_of_nonneg_right hf (by positivity : (0:ℝ) ≤ 1/2^2668)).trans (by norm_num)

variable [Nonempty ρ] [Nonempty α]

theorem second (hf : Light F) (hg : Light G) (P : RingTape → ρ → α → α → β → Prop)
    (h : ∀ R z x x' y y', P R z x x' y → P R z x x' y' →
      rect (F R x) (F R x') (G R y) (G R y')) :
    (𝔼 R, 𝔼 z, 𝔼 x, 𝔼 x', 𝔼 y, flag (P R z x x' y)) ≤ 1/2^1307 := by
  refine (Finset.expect_le_expect fun R _ => half _ _ _ (h R)).trans ?_
  rw [← Finset.expect_mul,Finset.expect_add_distrib]
  exact (mul_le_mul_of_nonneg_right (add_le_add hf hg)
    (by positivity : (0:ℝ) ≤ 1/2^1324)).trans (by norm_num)
end Circuit.Rectangle
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
