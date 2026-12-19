module
public import FormalProof4FHE.TFHE.PBSRectanglePoint
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rectangle
open Double Triple.Dormant Fiber Smooth
set_option exponentiation.threshold 50000

def exactAt (a : Suffix → ℤ) (x y : Space) :=
  ∀ i, pair x y i ≡ a i [ZMOD 2^32]

theorem exactAt_bound (a : Suffix → ℤ) (x : Space) :
    (𝔼 y, flag (exactAt a x y)) ≤ 1/2^12608 := by
  refine le_trans (Five.unique_bound (exactAt a x) ?_) ?_
  · intro y z hy hz
    funext i
    have hh := (hy i).trans (hz i).symm
    apply Fin.ext
    norm_num [Int.ModEq,pair] at hh
    omega
  rw [space_card,Nat.cast_pow,Nat.cast_ofNat]

theorem joint_exactAt (a b c : Suffix → ℤ) (x y : Space) :
    (𝔼 x', 𝔼 y', flag (exactAt a x y ∧ exactAt b y x' ∧ exactAt c x y')) ≤
      flag (exactAt a x y) * ((1/2^12608)^2) := by
  have hh (x' y' : Space) : flag (exactAt a x y ∧ exactAt b y x' ∧ exactAt c x y') =
      flag (exactAt a x y) * (flag (exactAt b y x') * flag (exactAt c x y')) := by
    unfold flag
    split_ifs <;> simp_all
  simp only [hh,← Finset.mul_expect]
  rw [← Finset.expect_mul,sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (exactAt_bound _ _) (exactAt_bound _ _)
    (Finset.expect_nonneg (fun _ _ => flag_nonneg _)) (by positivity)) (flag_nonneg _)

abbrev Pair := Space × Space

theorem table_bound (t : Book) :
    (𝔼 x : Pair, 𝔼 y : Pair, flag (allowed t x.1 x.2 y.1 y.2)) ≤ (1/2^12608)^3 := by
  simp only [← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  rw [Finset.expect_comm]
  unfold allowed
  refine (Finset.expect_le_expect fun _ _ => joint_exactAt _ _ _ _ _).trans ?_
  rw [← Finset.expect_mul,pow_succ' (1/2^12608:ℝ) 2]
  exact mul_le_mul_of_nonneg_right (exactAt_bound _ _) (by positivity)

def possible (x y : Pair) := ∃ t : Book, allowed t x.1 x.2 y.1 y.2

theorem uniform : (𝔼 x, 𝔼 y, flag (possible x y)) ≤ 1/2^2594 := by
  refine le_trans (b := 𝔼 x : Pair, 𝔼 y : Pair,
    ∑ t : Book, flag (allowed t x.1 x.2 y.1 y.2)) ?_ ?_
  · exact Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ => union_flags _
  simp only [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun t _ => table_bound t)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_prod,codes,places,Fintype.card_fin,
    show switched stock = 394 by rfl]
  norm_num
end Circuit.Rectangle
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
