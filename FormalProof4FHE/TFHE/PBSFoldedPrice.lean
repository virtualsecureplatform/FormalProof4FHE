module
public import FormalProof4FHE.TFHE.PBSFoldedRewind
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Folded
open Double Triple.Dormant Fiber Smooth
set_option exponentiation.threshold 40000
variable (s : Setup stock) (t : Twiddles) (r : RowWords) (b : Bool)
    (i j : Fin 2048) (v : Vector) (z : Suffix → ℤ)

def rate := 1/2^6930 + 1/2^8169 + 630*gridCost

theorem common :
    (𝔼 u, 𝔼 R, flag (region b z
      (diffMask (refTrial s t r u i) (refTrial s t r v j) R stock.n))) ≤ rate := by
  have he := add_le_add (Coincide.identical_mean s t r i j v)
    (Finset.expect_le Finset.univ_nonempty fun u _ =>
      separated (refTrial s t r u i) (refTrial s t r v j) b z)
  simp only [← Finset.expect_add_distrib] at he
  refine le_trans ?_ he
  refine Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun R _ => ?_
  exact flag_union fun h => or_iff_not_imp_right.mpr fun hn =>
    rewind _ _ b z R (common_ref _ _ _ _ _ _ _) hn _ le_rfl h

abbrev Noise := Suffix → Fin 21624

def volume : ℝ := (283768/4294967296)^394

theorem budget :
    ((Fintype.card Space:ℝ) * (1/(Fintype.card Noise:ℝ) * rate)) * volume ≤ 1/2^5458 := by
  rw [space_card,show Fintype.card Noise = 21624^394 by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin];rfl]
  norm_num [rate,gridCost,volume]
end Circuit.Folded
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
