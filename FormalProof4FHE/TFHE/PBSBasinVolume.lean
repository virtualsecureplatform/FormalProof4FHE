module
public import FormalProof4FHE.TFHE.PBSBasinIdentical
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Basin
open Triple.Dormant Double Fiber Coincide
set_option exponentiation.threshold 18000
open Merge (representative)
variable (s : Setup stock) (t : Twiddles) (r : RowWords)
  (i j : Fin 2048) (v : Bins)

theorem window :
    (𝔼 u, 𝔼 R, flag (box (diffMask (refTrial s t r (representative u) i)
      (refTrial s t r (representative v) j) R stock.n))) ≤ price v + 1/2^8167 := by
  have he := add_le_add (identical_average s t r i j v)
    (Finset.expect_le Finset.univ_nonempty fun u _ =>
      arrives_bound (refTrial s t r (representative u) i) (refTrial s t r (representative v) j))
  simp only [← Finset.expect_add_distrib] at he
  refine le_trans ?_ (he.trans (by rw [add_assoc];exact add_le_add le_rfl (by norm_num)))
  refine Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun R _ => ?_
  exact flag_union fun h => or_iff_not_imp_right.mpr fun hn =>
    backwards _ _ (common_ref _ _ _ _ _ _ _) R hn _ le_rfl h
end Circuit.Basin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
