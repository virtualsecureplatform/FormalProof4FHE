module
public import FormalProof4FHE.TFHE.PBSSmoothSpace
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Smooth
open Double Triple.Dormant Fiber
set_option exponentiation.threshold 18000

theorem space_card : Fintype.card Space = 2^12608 := by
  simp only [Space,Word,Fintype.card_fun,Fintype.card_fin,← pow_mul]
  rfl

theorem offset_card : Fintype.card Offset = 22272^394 := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  rfl

theorem ratio : (Fintype.card Space:ℝ) / (Fintype.card Offset:ℝ) ≤ 2^6918 := by
  refine (div_le_iff₀ (by positivity)).mpr ?_
  exact_mod_cast (show Fintype.card Space ≤ 2^6918 * Fintype.card Offset by
    rw [space_card,offset_card]
    decide +kernel)
end Circuit.Smooth
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
