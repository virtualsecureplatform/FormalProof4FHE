module
public import FormalProof4FHE.TFHE.PBSMosaicGram
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mosaic
open Double Triple.Dormant Fiber
set_option exponentiation.threshold 20000
variable {α β : Type} [Fintype α] [Fintype β]

theorem swap {γ δ ε : Type} [Fintype γ] [Fintype δ] [Fintype ε] (H : γ → δ → ε → ℝ) :
    (𝔼 r, 𝔼 a, 𝔼 b, H r a b) = 𝔼 a, 𝔼 b, 𝔼 r, H r a b := by
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun _ _ => Finset.expect_comm _ _ _

theorem norm (f : α → RingTape → Stamp) (h : sparse f) :
    (𝔼 R, 𝔼 u, 𝔼 v, kernel (f u R) (f v R)) ≤ energy * risk := by
  rw [swap]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by unfold energy;positivity))
  simp only [Finset.mul_expect]
  exact Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ =>
    Finset.expect_le_expect fun _ _ => upper _ _

theorem limit (p : ℝ) (h : 2 * (floorCost * p) ≤ energy * risk + energy * risk) :
    p ≤ 1/2^6928 := by
  have he : 2 * (floorCost * p) ≤ 2 * (floorCost * (1/2^6928)) :=
    h.trans (by norm_num [energy,floorCost,risk])
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left he (by norm_num))
    (by unfold floorCost;positivity)

/-- Translated comparisons even when the target uses the same blind-rotation tape.
The two counting spaces may differ. The sparse bounds are averaged over the tape. -/
theorem translated (f : α → RingTape → Stamp) (g : β → RingTape → Stamp)
    (hf : sparse f) (hg : sparse g) (a : RingTape → Stamp) :
    (𝔼 u, 𝔼 v, 𝔼 R, flag (fits 64 (f u R - (g v R + a R)))) ≤ 1/2^6928 := by
  apply limit
  rw [←swap (fun R u v => flag (fits 64 (f u R - (g v R + a R))))]
  refine le_trans ?_ (add_le_add (norm f hf) (norm g hg))
  rw [← Finset.expect_add_distrib,Finset.mul_expect,Finset.mul_expect]
  apply Finset.expect_le_expect
  intro R _
  refine le_trans ?_ (gram (fun u => f u R) (fun v => g v R) (a R))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp only [Finset.mul_expect]
  exact Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ => lower _ _
end Circuit.Mosaic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
