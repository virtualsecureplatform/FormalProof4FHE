module
public import FormalProof4FHE.TFHE.PBSCellShiftMatch
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.CellShift
open Double Triple.Dormant Fiber
open AngleCount (matchAt hits thin)
set_option exponentiation.threshold 20000
variable (s : Setup stock) (t : Twiddles) (r : RowWords) (q : Trial)
    (J : Vector → Index) (i : Index)
variable {A : Poly → Prop} {c : ℝ} (ha : AngleCount.Test A c)

variable (hc : ∀ v i, Common (refTrial s t r v i) q)
include ha hc

theorem residual :
    (𝔼 u, 𝔼 R, flag (persist s t r q (J u) A u R)) ≤ earlier c := by
  refine le_trans (b := 𝔼 u, 𝔼 R, ∑ i, flag (persist s t r q i A u R)) ?_ ?_
  · refine Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun R _ => ?_
    exact Finset.single_le_sum (f := fun i => flag (persist s t r q i A u R))
      (fun _ _ => flag_nonneg _) (Finset.mem_univ (J u))
  simp only [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun i _ => (common_row s t r q i A).trans
    (div_le_div_of_nonneg_right (before s t r q i ha (fun v => hc v i))
      (by norm_num : (0:ℝ) ≤ 2048))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card Index = 2048 by simp [Index],
    nsmul_eq_mul,Nat.cast_ofNat]
  ring

def price (c : ℝ) := c + 1/2^8169 + earlier c

/-- The initial cell may be a function of the complete comparison mask.
Only the term where the last row is equal needs a sum over possible cells. -/
theorem varying :
    (𝔼 u, 𝔼 R, flag (A (diffMask (refTrial s t r u (J u)) q R stock.n))) ≤ price c := by
  have he := add_le_add (add_le_add
    (Finset.expect_le Finset.univ_nonempty fun v _ =>
      AngleCount.separated ha (refTrial s t r v (J v)) q last)
    (Finset.expect_le Finset.univ_nonempty fun v _ =>
      Coincide.periodic_bound (refTrial s t r v (J v)))) (residual s t r q J ha hc)
  refine le_trans ?_ he
  simp only [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun R _ =>
    AngleCount.point s t r (J u) q R last u ha (fun v => hc v _)
end Circuit.CellShift
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
