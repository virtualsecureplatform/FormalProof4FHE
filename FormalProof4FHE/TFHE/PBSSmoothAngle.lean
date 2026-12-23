module
public import FormalProof4FHE.TFHE.PBSSmoothRewind
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Smooth
open Double Triple.Dormant Fiber
open Signed (later no_later)

set_option exponentiation.threshold 18000

variable (s : Setup stock) (t : Twiddles) (r : RowWords) (i j : Fin 2048) (v : Vector) (z : Suffix → ℤ)

theorem for_angles (u : Vector) (h : later v u) :
    (𝔼 R, flag (box z (diffMask (refTrial s t r u i) (refTrial s t r v j) R stock.n))) ≤ 1/2^6903 := by
  obtain ⟨g,k,hg,hu,hm⟩ := h
  let p := refTrial s t r u i
  let q := refTrial s t r v j
  have hp : p.addr.mask = lift u := pilot_mask s u i _
  have hq : q.addr.mask = lift v := pilot_mask s v j _
  apply Smooth.fixed_bound p q z (common_ref _ _ _ _ _ _ _) k
  · refine ⟨g,hg,initial_live _ _ ?_⟩
    rw [angle,hp]
    exact hu
  rw [mismatch,angle,angle,hp,hq]
  exact hm

theorem common_bound :
    (𝔼 u, 𝔼 R, flag (box z (diffMask (refTrial s t r u i) (refTrial s t r v j) R stock.n))) ≤ 1/2^6902 := by
  refine le_trans (b := 𝔼 u, (flag (¬ later v u) + 1/2^6903)) ?_ ?_
  · apply Finset.expect_le_expect
    intro u _
    by_cases h : later v u
    · exact (for_angles s t r i j v z u h).trans
        (le_add_of_nonneg_left (flag_nonneg _))
    rw [flag_true h]
    refine le_trans ?_ (le_add_of_nonneg_right (by norm_num))
    apply Finset.expect_le Finset.univ_nonempty
    intro R _
    unfold flag
    split <;> norm_num
  rw [Finset.expect_add_distrib,Fintype.expect_const]
  exact (add_le_add_left (no_later v) _).trans (by norm_num)

end Circuit.Smooth
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
