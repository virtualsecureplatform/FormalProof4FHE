module
public import FormalProof4FHE.TFHE.PBSNarrowArea
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Narrow
open Double Triple.Dormant Fiber Smooth
open Rectangle (alternating pair rect Code Choice reconstruct)
set_option exponentiation.threshold 60000

variable (s : Setup stock) (t : Twiddles) (r : RowWords) (i : Fin 2048) (v : Vector)
local notation "M" => sample s t r i
local notation "T" => fun v => refTrial s t r v i

theorem actual (R : RingTape) (y w : Space) (a : Vector)
    (h : trialAt (M R a) (M R v) y w) :
    meets y w (diffMask ((T) a) ((T) v) R stock.n) := by
  refine ⟨M R a,M R v,fun j => ?_,h⟩
  have he := (extract_at (((T) v).state R stock.n) j).sub (extract_at (((T) a).state R stock.n) j)
  rw [neg_sub_neg] at he
  exact he.symm

theorem avg :
    (𝔼 u, 𝔼 v, AngleCount.cost (bill u v)) ≤ 1/2^2721 := by
  simp only [AngleCount.cost,Finset.expect_add_distrib,Fintype.expect_const,← Finset.mul_expect]
  have hu : (𝔼 u, 𝔼 v, bill u v) ≤ 7/2^2724 := uniform
  refine (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add hu le_rfl) (by norm_num : (0:ℝ) ≤ 2048/2047))).trans ?_
  norm_num

theorem fixed (y w : Space) :
    (𝔼 u, 𝔼 R, flag (trialAt (M R u) (M R v) y w)) ≤ AngleCount.cost (bill y w) := by
  refine le_trans ?_ (AngleCount.final s t r i ((T) v) (test y w)
    (fun _ => common_ref _ _ _ _ _ _ _))
  exact Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun R _ =>
    monoFlag (actual s t r i v R y w u)

theorem boot : Fine M := by
  unfold Fine
  rw [Exposure.reorder,Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro v _
  unfold area
  have he (u : Vector) :
      (𝔼 R, 𝔼 y, 𝔼 w, flag (trialAt (M R u) (M R v) y w)) =
      𝔼 y, 𝔼 w, 𝔼 R, flag (trialAt (M R u) (M R v) y w) := Exposure.reorder _
  simp only [he]
  rw [Exposure.reorder]
  exact le_trans (Finset.expect_le_expect fun _ _ =>
    Finset.expect_le_expect fun _ _ => fixed s t r i v _ _) avg

end Circuit.Narrow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
