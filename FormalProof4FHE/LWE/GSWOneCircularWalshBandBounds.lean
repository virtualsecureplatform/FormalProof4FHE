import FormalProof4FHE.LWE.GSWOneCircularWalshProductSecurity

/-! # Walsh amplitudes and coefficient magnitudes -/

open scoped BigOperators Classical

namespace FormalProof4FHE.LWE.GSWOneCircular.WalshBand

open Prediction
open Parity (walsh combine)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open WalshProduct

/-! ## First and fourth powers of Walsh amplitudes of a character -/

section

variable {G : Type} [AddCommGroup G] [Fintype G] {n r h b u : ℕ}
local notation "Dual" => AddChar G ℂ
local notation "Rows" => Fin n → G

noncomputable def oneNorm (z : ℂ) := ∑ b, ‖(1 + sign b * z) / 2‖

noncomputable def collision (z : ℂ) := ∑ b, coin z b ^ 2

theorem oneNorm_square {z : ℂ} (hz : ‖z‖ = 1) :
    oneNorm z ^ 2 ≤ 17/6 - 3/2 * collision z := by
  let x := ‖(1 + sign true * z) / 2‖
  let y := ‖(1 + sign false * z) / 2‖
  have he : x^2 + y^2 = 1 := by simpa only [Fintype.sum_bool] using! coin_sum hz
  rw [oneNorm,collision,Fintype.sum_bool,Fintype.sum_bool]
  change (x+y)^2 ≤ 17/6 - 3/2*((x^2)^2 + (y^2)^2)
  have hi : (x^2)^2 + (y^2)^2 = 1 - 2*(x*y)^2 := by
    linear_combination (x^2+y^2+1)*he
  rw [hi]
  nlinarith [sq_nonneg (3*x*y - 1)]

theorem collision_mean (χ : Dual) (ho : 2 < addOrderOf χ) :
    (𝔼 x, collision (χ x)) = 3/4 := by
  simp only [collision,Fintype.sum_bool,Finset.expect_add_distrib,moment_exact ho]
  norm_num [Nat.centralBinom, Nat.choose]

theorem oneNorm_mean (χ : Dual) (ho : 2 < addOrderOf χ) :
    (𝔼 x, oneNorm (χ x)^2) ≤ 41/24 := by
  refine (Finset.expect_le_expect (fun x _ ↦ oneNorm_square (χ.norm_apply x))).trans ?_
  rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty,
    ← Finset.mul_expect,collision_mean χ ho]
  norm_num

theorem fourth (z : Fin n → ℂ) : (∑ w, ‖factor z w‖^4) = ∏ i, collision (z i) := by
  conv_lhs =>
    enter [2,w]
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,factor_sq,← Finset.prod_pow]
  exact (Fintype.prod_sum (fun i b ↦ coin (z i) b ^ 2)).symm

theorem total (z : Fin n → ℂ) : (∑ w, ‖factor z w‖) = ∏ i, oneNorm (z i) := by
  simp only [factor,norm_prod]
  exact (Fintype.prod_sum (fun i b ↦ ‖(1 + sign b * z i) / 2‖)).symm

theorem fourth_mean (χ : Dual) (ho : 2 < addOrderOf χ) :
    (𝔼 T : Rows, ∑ w, ‖factor (χ ∘ T) w‖^4) = (3/4:ℝ)^n := by
  simp only [fourth,Function.comp_apply]
  rw [product_mean (fun (_ : Fin n) x ↦ collision (χ x)),collision_mean χ ho,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem total_mean (χ : Dual) (ho : 2 < addOrderOf χ) :
    (𝔼 T : Rows, (∑ w, ‖factor (χ ∘ T) w‖)^2) ≤ (41/24:ℝ)^n := by
  simp only [total,← Finset.prod_pow,Function.comp_apply]
  rw [product_mean (fun (_ : Fin n) x ↦ oneNorm (χ x)^2),
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact pow_le_pow_left₀ (Finset.expect_nonneg (fun _ _ ↦ sq_nonneg _)) (oneNorm_mean χ ho) _

end

/-! ## Partitioning the orientation response by coefficient magnitude -/

section

variable {G : Type} [AddCommGroup G] {n r h b u : ℕ}
local notation "Dual" => AddChar G ℂ
local notation "K" => Bits n
local notation "Fn" => Bits n → ℝ
local notation "Rows" => Fin n → G

/-- Write d = ⌊n/5⌋. The retained frequencies have magnitudes between
2^(-2d) and 2^(-d). -/
noncomputable def cutoff (n : ℕ) := (2 : ℝ)^(n/5)

noncomputable def big (f : Fn) : Finset K := Finset.univ.filter fun w ↦
  1 ≤ cutoff n * |coefficient f w|

noncomputable def tiny (f : Fn) : Finset K := (big f)ᶜ.filter fun w ↦
  cutoff n ^ 2 * |coefficient f w| ≤ 1

noncomputable def band (f : Fn) : Finset K := (big f)ᶜ \ tiny f

noncomputable def part (f : Fn) (A : Finset K) (s : K) :=
  ∑ w ∈ A, (walsh w s : ℝ) * coefficient f w

theorem band_iff (f : Fn) (w : K) :
    w ∈ band f ↔ cutoff n * |coefficient f w| < 1 ∧
      1 < cutoff n ^ 2 * |coefficient f w| := by
  simp only [band,tiny,big,Finset.mem_sdiff,Finset.mem_compl,Finset.mem_filter,
    Finset.mem_univ,true_and,not_le]
  by_cases he : cutoff n * |coefficient f w| < 1 <;> simp [he]

theorem partition (f : Fn) (s : K) :
    part f (band f) s + part f (tiny f) s + part f (big f) s = f s := by
  unfold part band tiny
  rw [Finset.sum_sdiff (Finset.filter_subset _ _),Finset.sum_compl_add_sum,
    inversion]

theorem cut_signal (χ : Dual) (T : Rows) (f : Fn) (A : Finset K) :
    signal χ T (part f A) = ∑ w ∈ A, ↑(coefficient f w) * factor (χ ∘ T) w := by
  simp only [signal,part,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast,
    Finset.sum_mul,Finset.expect_sum_comm,← factor_eq,Finset.mul_expect]
  exact Finset.sum_congr rfl fun w _ ↦ Finset.expect_congr rfl fun s _ ↦ by ring

theorem cut_bound (χ : Dual) (T : Rows) (f : Fn) (A : Finset K) :
    ‖signal χ T (part f A)‖ ≤ ∑ w ∈ A, |coefficient f w| * ‖factor (χ ∘ T) w‖ := by
  rw [cut_signal]
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]

theorem cut_square (χ : Dual) (T : Rows) (f : Fn) (hf : ∀ s, |f s| ≤ 1) (A : Finset K) :
    ‖signal χ T (part f A)‖^2 ≤ ∑ w ∈ A, ‖factor (χ ∘ T) w‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (cut_bound χ T f A) _).trans
    ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
  refine mul_le_of_le_one_left (by positivity) ?_
  exact (Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ sq_nonneg _)).trans (energy _ hf)

theorem large_count (f : Fn) (hf : ∀ s, |f s| ≤ 1) : ((big f).card:ℝ) ≤ cutoff n ^ 2 := by
  calc
    _ = ∑ _ ∈ big f, (1:ℝ) := by simp
    _ ≤ ∑ w ∈ big f, (cutoff n * |coefficient f w|)^2 := by
      refine Finset.sum_le_sum fun w hw ↦ one_le_pow₀ (Finset.mem_filter.mp hw).2
    _ ≤ _ := by
      simp only [mul_pow,← Finset.mul_sum]
      exact mul_le_of_le_one_right (sq_nonneg _) ((Finset.sum_le_univ_sum_of_nonneg
        (fun _ ↦ sq_nonneg _)).trans (energy _ hf))

theorem large_power (χ : Dual) (T : Rows) (f : Fn) (hf : ∀ s, |f s| ≤ 1) :
    ‖signal χ T (part f (big f))‖^4 ≤ cutoff n^2 * ∑ w, ‖factor (χ ∘ T) w‖^4 := by
  rw [show (4:ℕ) = 2*2 by decide,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (cut_square χ T f hf _) 2).trans ?_
  have hh := Finset.sum_mul_sq_le_sq_mul_sq (big f) (fun _ ↦ (1:ℝ))
    (fun w ↦ ‖factor (χ ∘ T) w‖^2)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hh
  refine hh.trans (mul_le_mul (large_count _ hf) ?_ (by positivity) (sq_nonneg _))
  simp only [pow_mul]
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ sq_nonneg _)

theorem small_power (χ : Dual) (T : Rows) (f : Fn) :
    ‖signal χ T (part f (tiny f))‖^2 ≤ (∑ w, ‖factor (χ ∘ T) w‖)^2 / cutoff n^4 := by
  have ht : 0 < cutoff n := by unfold cutoff; positivity
  rw [le_div_iff₀ (by positivity),mul_comm,show (4:ℕ) = 2*2 by decide,
    pow_mul (cutoff n),← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left
    (cut_bound χ T f (tiny f)) (sq_nonneg _)).trans ?_) _
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg (s := tiny f) (fun _ ↦ norm_nonneg _))
  refine Finset.sum_le_sum fun w hw ↦ ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _) (Finset.mem_filter.mp hw).2

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshBand
