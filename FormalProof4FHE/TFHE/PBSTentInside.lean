module
public import FormalProof4FHE.TFHE.PBSTentThin
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Tent
open Double Triple.Dormant Fiber Smooth Rectangle
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
set_option exponentiation.threshold 8192
variable {ρ α : Type} [Fintype ρ] [Nonempty ρ] [Fintype α]
  (v : Exposure.Trace ρ) (b t : ℕ) (F : RingTape → α → Space)
  (Q : RingTape → ρ → Space → Space → Space → Prop)

theorem inner (hf : Light F) (hg : Available v b)
    (hq : ∀ R z z' x x' y, (∀ j < b, v.get R z j = v.get R z' j) →
      Q R z x x' y → Q R z' x x' y)
    (hr : ∀ R z x x' y y', Q R z x x' y → Q R z x x' y' → rect x x' y y') :
    (𝔼 R, 𝔼 z, 𝔼 u, 𝔼 w, flag (v.ok R z b ∧ ¬thick v b t R (v.get R z b) ∧
      Q R z (F R u) (F R w) (v.get R z b))) ≤ 2^(t+1) * (1/2^2184) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (area_bound F hf) (by positivity))
  simp only [Finset.mul_expect]
  refine Finset.expect_le_expect fun R _ => ?_
  rw [Exposure.reorder]
  exact Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun w _ =>
    (normal v b t hg).2 R (fun z => Q R z (F R u) (F R w)) _ _
      (fun z z' y => hq R z z' _ _ y) (fun z => hr R z _ _)
end Circuit.Tent
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
