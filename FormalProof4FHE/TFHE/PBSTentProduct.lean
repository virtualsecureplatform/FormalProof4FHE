module
public import FormalProof4FHE.TFHE.PBSTentRegion
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Tent
open Double Triple.Dormant Fiber Smooth Rectangle
set_option exponentiation.threshold 18000

def table (x y : Space) := ∏ i, word (x i) (y i)

theorem nonneg (x y : Word) : 0 ≤ word x y := by
  unfold word
  positivity

theorem pos (x y : Space) : 0 ≤ table x y :=
  Finset.prod_nonneg fun _ _ => nonneg _ _

theorem product (F : Suffix → Word → ℝ) (h : ∀ i, (𝔼 x, F i x) = rate) :
    (𝔼 z : Space, ∏ i, F i (z i)) ≤ 1/2^2200 := by
  rw [Slope.factor_mean]
  simp only [h,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    show switched stock = 394 by rfl]
  norm_num [rate]

theorem left_avg (x : Space) : (𝔼 y, table x y) ≤ 1/2^2200 :=
  product (fun i => word (x i)) (fun _ => row _)

theorem right_avg (y : Space) : (𝔼 x, table x y) ≤ 1/2^2200 :=
  product (fun i x => word x (y i)) (fun _ => column _)

theorem together (F : Suffix → Jitter → ℝ) :
    (𝔼 z : Offset, ∏ i, F i (z i)) = ∏ i, 𝔼 x, F i x := by
  simp only [Fintype.expect_eq_sum_div_card,Finset.prod_div_distrib,
    Fintype.prod_sum,Finset.prod_const,Finset.card_univ,Offset,Fintype.card_fun,Nat.cast_pow]

def allowance (x x' : Space) :=
  𝔼 d, 𝔼 e, table (x + widen d) (x' + widen e)

theorem combined (x y : Space) : allowance x y = ∏ i, mean (x i) (y i) := by
  have h (d : Offset) : (𝔼 e, table (x + widen d) (y + widen e)) =
      ∏ i, 𝔼 j, word (shift (x i) (d i)) (shift (y i) j) :=
    together (fun i j => word (shift (x i) (d i)) (shift (y i) j))
  simp only [allowance,h]
  exact together (fun i u => 𝔼 j, word (shift (x i) u) (shift (y i) j))

theorem fixed (x x' : Space) (P : Space → Prop)
    (h : ∀ y w, P y → P w → rect x x' y w) :
    (𝔼 v, flag (Slope.image P v)) ≤ allowance x x' := by
  rw [combined]
  by_cases hp : ∃ y, P y
  · obtain ⟨w,hw⟩ := hp
    let A := fun i => window (Rectangle.pair x w i) (Rectangle.pair x' w i) (x i) (x' i)
    refine le_trans (b := 𝔼 y : Space, ∏ i, flag (A i (y i))) ?_ ?_
    · refine Finset.expect_le_expect fun y _ => ?_
      by_cases hy : Slope.image P y
      · rw [flag_true hy]
        obtain ⟨z,e,hz,rfl⟩ := hy
        have ht (i) : flag (A i ((z+widen e) i)) = 1 := flag_true (access _ _ _ _ e (h z w hz hw) i)
        simp only [ht,Finset.prod_const_one,le_refl]
      rw [flag_false hy]
      exact Finset.prod_nonneg fun _ _ => flag_nonneg _
    rw [Slope.factor_mean (fun i z => flag (A i z))]
    exact Finset.prod_le_prod₀ (fun _ _ => Finset.expect_nonneg fun _ _ => flag_nonneg _)
      (fun _ _ => region _ _ _ _)
  simp only [Slope.image,not_exists.mp hp _,false_and,exists_const_iff,and_false,flag_false not_false,
    Fintype.expect_const]
  exact Finset.prod_nonneg fun _ _ => mean_nonneg _ _
end Circuit.Tent
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
