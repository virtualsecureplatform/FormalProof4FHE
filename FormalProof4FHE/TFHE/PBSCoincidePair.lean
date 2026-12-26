module
public import FormalProof4FHE.TFHE.PBSCoincideOpposite
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Coincide
open Triple.Dormant Double Fiber
set_option exponentiation.threshold 18000

variable (s : Setup stock) (r : RowWords)

theorem split (x y : Stored) :
    (𝔼 W, flag (same s r (twice x) (twice y) W)) ≤
      1/2^6930 + flag (pattern (twice x) = pattern (twice y)) * (1/2^6300) +
        flag (box (x false - y false)) := by
  by_cases h : either (twice x) (twice y)
  · refine le_trans (b := 1/2^6930) ?_
      ((le_add_of_nonneg_right (mul_nonneg (flag_nonneg _) (by positivity))).trans
        (le_add_of_nonneg_right (flag_nonneg _)))
    rcases h with h|h
    · exact one_mask _ _ _ _ h
    refine le_trans ?_ (one_mask s r _ _ h)
    exact Finset.expect_le_expect fun _ _ => monoFlag Eq.symm
  obtain ⟨hp,ho|he⟩ := cases_of_no_single _ _ h
  · rw [flag_true hp,one_mul]
    exact (opposite_bound s r _ _ ho).trans
      ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (flag_nonneg _)))
  refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg (by positivity)
    (mul_nonneg (flag_nonneg _) (by positivity))))
  exact Finset.expect_le Finset.univ_nonempty fun W _ => monoFlag (full _ _ W _ _ he)

variable (t : Twiddles) (i j : Fin 2048) (v : Vector)

def meets (u : Vector) (R : RingTape) (W : SwitchMasks) :=
  same (withRing s R) r (Double.result s t r u i R) (Double.result s t r v j R) W

theorem mean :
    (𝔼 u, 𝔼 R, 𝔼 W, flag (meets s r t i j v u R W)) ≤ 3/2^6930 := by
  let p := fun u => refTrial s t r u i
  let q := refTrial s t r v j
  have he (u : Vector) (R : RingTape) :
      (𝔼 W, flag (meets s r t i j v u R W)) ≤
        1/2^6930 + flag (matchEvent (p u) q true R) * (1/2^6300) +
          flag (box (diffMask (p u) q R stock.n)) := by
    refine (split (withRing s R) r ((p u).state R stock.n) (q.state R stock.n)).trans ?_
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (monoFlag fun h => ⟨0,h⟩) (by positivity))) le_rfl
  refine (Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun R _ => he u R).trans ?_
  simp only [Finset.expect_add_distrib,Fintype.expect_const,← Finset.expect_mul]
  exact (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Fiber.common_bound s t r i j v true) (by positivity)))
      (volume_mean s t r i j v)).trans (by norm_num)
end Circuit.Coincide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
