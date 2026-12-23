module
public import FormalProof4FHE.TFHE.PBSBasinLaw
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
open Merge (Frame Key advanceState)
variable (rows : RowLaws stock) (t : Twiddles)

theorem count : Fintype.card Frame * (5*2^286+1) ≤ 6964 * 2^7217 := by
  simp only [Frame,Transport.Angles,RoundIdx,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin]
  decide +kernel

/-- The two starting frames are counted uniformly. The table, row
errors, secret and both sets of masks remain shared. -/
theorem moment :
    Merge.moment (Merge.keys rows) (uniform Frame) (fun _ _ => True) (advanceState t) ≤
      6964 := by
  have he := mean_over_keys t rows
  rw [Merge.exchange _ (collide t)] at he
  rw [Merge.moment,Merge.split _ _ (fun k => Merge.together (fun _ => True) (advanceState t k)),
    ←uniform_prod]
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ he) (by positivity)) ?_
  · refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    rw [← uniform_mean]
    exact measureReal_mono (fun p hp => hp.2.2) (measure_ne_top _ _)
  rw [show cap = (5*2^286+1)/2^7217 by norm_num [cap],← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact_mod_cast count
end Circuit.Basin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
