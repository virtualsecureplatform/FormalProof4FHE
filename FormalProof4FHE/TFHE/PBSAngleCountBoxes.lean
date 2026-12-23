module
public import FormalProof4FHE.TFHE.PBSAngleCountDecay
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.AngleCount
open Triple.Dormant Double Fiber
open Smooth
set_option exponentiation.threshold 40000
variable (s : Setup stock) (t : Twiddles) (r : RowWords)
    (i j : Fin 2048) (v : Vector) (z : Suffix → ℤ)
local notation "p" => (fun u => refTrial s t r u i)
local notation "q" => refTrial s t r v j


set_option maxRecDepth 12000 in
theorem smooth : Test (box z) (1/2^6914) where
  respects _ _ he h a := (h a).congr ((he _).symm.add_right _)
  spread _ h := Smooth.box_bound h z
  nonneg := by positivity

theorem unfolded :
    (𝔼 u, 𝔼 R, flag (box z (diffMask (p u) q R stock.n))) ≤ cost (1/2^6914) :=
  final s t r i q (smooth z) fun _ => common_ref _ _ _ _ _ _ _

variable (b : Bool)
theorem test : Test (Folded.region b z) Folded.gridCost where
  respects _ _ he h a := (h a).congr (((he _).symm.mul_left _).add_right _)
  spread _ h := Folded.box h b z
  nonneg := by unfold Folded.gridCost;positivity

theorem folded :
    (𝔼 u, 𝔼 R, flag (Folded.region b z (diffMask (p u) q R stock.n))) ≤ cost Folded.gridCost :=
  final s t r i q (test z b) fun _ => common_ref _ _ _ _ _ _ _

theorem smooth_price :
    (Fintype.card Space:ℝ) * (1/(Fintype.card Offset:ℝ) * cost (1/2^6914)) ≤ 2^4 := by
  rw [space_card,offset_card]
  norm_num [cost]

/-- Relative factor on the previous per-request price. -/
def discount : ℚ := 63/1000

theorem folded_price :
    (Fintype.card Space:ℝ) * (1/(Fintype.card Folded.Noise:ℝ) * cost Folded.gridCost) *
      Folded.volume ≤ (discount:ℝ)^2 / 2^5458 := by
  rw [space_card,show Fintype.card Folded.Noise = 21624^394 by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin];rfl]
  norm_num [discount,cost,Folded.gridCost,Folded.volume]

end Circuit.AngleCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
