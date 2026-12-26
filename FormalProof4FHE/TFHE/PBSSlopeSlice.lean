module
public import FormalProof4FHE.TFHE.PBSSlopeMatch
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slope
open Double Triple.Dormant Fiber Smooth Rectangle
def amount (d : Delta) (x x' : Word) :=
  (height 6 d.val:ℝ) * (∑ p : Limits, flag (matchesAt d p x x') * (1/Fintype.card Word))

def tax (x x' : Word) := ∑ d, amount d x x'

theorem nonnegative (d : Delta) (x x' : Word) : 0 ≤ amount d x x' :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_nonneg (flag_nonneg _) (by positivity))

theorem nonneg (x x' : Word) : 0 ≤ tax x x' :=
  Finset.sum_nonneg fun _ _ => nonnegative _ _ _

theorem slice (s t : ℤ) (x x' : Word) :
    (𝔼 y, flag (region s t x x' y)) ≤ tax x x' := by
  let d := code s t
  let P (c : Pieces s t) (p : Limits) (y : Word) :=
    matchesAt d p x x' ∧ -((x.val:ℤ)) - y.val ≡ start c + (p.1.val:ℤ) - 175616 [ZMOD 2^32]
  have he (c : Pieces s t) (p : Limits) :
      (𝔼 y, flag (P c p y)) ≤ flag (matchesAt d p x x') * (1/Fintype.card Word) := by
    by_cases hp : matchesAt d p x x'
    · rw [flag_true hp,one_mul]
      apply Five.unique_bound
      rintro y z ⟨_,hy⟩ ⟨_,hz⟩
      have hh := hy.trans hz.symm
      apply Fin.ext
      norm_num [Int.ModEq] at hh
      omega
    simp only [P,hp,false_and,flag_false not_false,Fintype.expect_const,zero_mul,le_refl]
  have hc (c : Pieces s t) :
      (𝔼 y, flag (∃ p, P c p y)) ≤
        ∑ p, flag (matchesAt d p x x') * (1/Fintype.card Word) := by
    refine le_trans (Finset.expect_le_expect fun _ _ => union_flags _) ?_
    rw [Finset.expect_sum_comm]
    exact Finset.sum_le_sum fun _ _ => he c _
  refine (Four.sum_bound (fun c y => ∃ p, P c p y) hc).trans ?_
  refine le_trans ?_ (Finset.single_le_sum (fun e _ => nonnegative e x x') (Finset.mem_univ d))
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (size _ _))
    (Finset.sum_nonneg fun _ _ => mul_nonneg (flag_nonneg _) (by positivity))
end Circuit.Slope
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
