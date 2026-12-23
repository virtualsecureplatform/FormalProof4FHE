module
public import FormalProof4FHE.TFHE.PBSSlopeMean
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slope
open Double Triple.Dormant Fiber Smooth Rectangle
set_option exponentiation.threshold 18000

def table (x x' : Space) := ∏ i, tax (x i) (x' i)

theorem table_nonneg (x x' : Space) : 0 ≤ table x x' :=
  Finset.prod_nonneg fun _ _ => nonneg _ _

theorem factor_mean (F : Suffix → Word → ℝ) :
    (𝔼 z : Space, ∏ i, F i (z i)) = ∏ i, 𝔼 x, F i x := by
  simp only [Fintype.expect_eq_sum_div_card,Finset.prod_div_distrib,
    Fintype.prod_sum,Finset.prod_const,Finset.card_univ,Space,Fintype.card_fun,Nat.cast_pow]

theorem product (F : Suffix → Word → ℝ) (h₀ : ∀ i x, 0 ≤ F i x)
    (h : ∀ i, (𝔼 x, F i x) ≤ factorPrice) :
    (𝔼 z : Space, ∏ i, F i (z i)) ≤ 1/2^1927 := by
  rw [factor_mean]
  refine (Finset.prod_le_prod₀ (fun _ _ => Finset.expect_nonneg fun _ _ => h₀ _ _)
    (fun i _ => h i)).trans ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,show switched stock = 394 by rfl]
  norm_num [factorPrice]

theorem left_avg (x : Space) : (𝔼 y, table x y) ≤ 1/2^1927 :=
  product (fun i => tax (x i)) (fun _ _ => nonneg _ _) (fun _ => row _)

theorem right_avg (y : Space) : (𝔼 x, table x y) ≤ 1/2^1927 :=
  product (fun i x => tax x (y i)) (fun _ _ => nonneg _ _) (fun _ => column _)

def viable (x x' w u v y : Space) :=
  ∀ i, region (Rectangle.pair x w i) (Rectangle.pair x' w i) (u i) (v i) (y i)

theorem per_table (x x' w u v : Space) :
    (𝔼 y, flag (viable x x' w u v y)) ≤ table u v := by
  let P := fun i => region (Rectangle.pair x w i) (Rectangle.pair x' w i) (u i) (v i)
  refine le_trans (b := 𝔼 y : Space, ∏ i, flag (P i (y i))) ?_ ?_
  · refine Finset.expect_le_expect fun y _ => ?_
    by_cases hy : viable x x' w u v y
    · simp only [flag_true hy,show ∀ i, flag (P i (y i)) = 1 from fun i => flag_true (hy i),
        Finset.prod_const_one,le_rfl]
    rw [flag_false hy]
    exact Finset.prod_nonneg fun _ _ => flag_nonneg _
  rw [factor_mean (fun i z => flag (P i z))]
  exact Finset.prod_le_prod₀ (fun _ _ => Finset.expect_nonneg fun _ _ => flag_nonneg _)
    (fun _ _ => slice _ _ _ _)
end Circuit.Slope
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
