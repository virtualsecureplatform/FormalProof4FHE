import FormalProof4FHE.LWE.GSWOneCircularWalshProductMoment

/-! # Testing subset sums by Walsh expansion -/

open scoped BigOperators Classical ComplexConjugate

namespace FormalProof4FHE.LWE.GSWOneCircular.WalshProduct

open Prediction
open Parity (walsh combine emptyBits)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open LeftoverHash (binarySubsetSum)

section

variable {G : Type} [AddCommGroup G] {n r t : ℕ}
local notation "Dual" => AddChar G ℂ
local notation "K" => Bits n
local notation "Fn" => Bits n → ℝ
local notation "Coords" => Finset (Fin n)

theorem subset_product (χ : Dual) (T : Fin n → G) (s : K) :
    χ (binarySubsetSum T s) = ∏ i, (if s i then χ (T i) else 1) := by
  unfold binarySubsetSum
  induction Finset.univ (α := Fin n) using Finset.induction_on with
  | empty => simp
  | @insert a Z ha ih =>
    rw [Finset.sum_insert ha,Finset.prod_insert ha,χ.map_add_eq_mul,ih]
    cases s a <;> simp

noncomputable def factor (z : Fin n → ℂ) (w : K) :=
  ∏ i, (1 + sign (w i) * z i) / 2

theorem factor_sq (z : Fin n → ℂ) (w : K) :
    ‖factor z w‖^2 = ∏ i, coin (z i) (w i) := by
  simp only [factor,norm_prod,← Finset.prod_pow,coin]

theorem factor_eq (χ : Dual) (T : Fin n → G) (w : K) :
    (𝔼 s, (walsh w s : ℂ) * χ (binarySubsetSum T s)) = factor (χ ∘ T) w := by
  let F := fun (i : Fin n) (b : Bool) ↦
    (Parity.bitSign (w i && b) : ℂ) * (if b then χ (T i) else 1)
  have hb (i : Fin n) :
      (𝔼 b, F i b) = (1 + sign (w i) * χ (T i)) / 2 := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
    cases h : w i <;> simp [F,h,sign,Parity.bitSign] <;> ring
  refine Eq.trans ?_ ((product_mean F).trans ?_)
  · refine Finset.expect_congr rfl (fun s _ ↦ ?_)
    simp only [subset_product,walsh,Int.cast_prod,← Finset.prod_mul_distrib,F]
  simp only [hb,factor,Function.comp_apply]

noncomputable def signal (χ : Dual) (T : Fin n → G) (f : Fn) :=
  𝔼 s, (f s : ℂ) * χ (binarySubsetSum T s)

theorem decomposition (χ : Dual) (T : Fin n → G) (f : Fn) :
    signal χ T f = ∑ w, (coefficient f w : ℂ) * factor (χ ∘ T) w := by
  conv_lhs =>
    unfold signal
    enter [2,s,1,1]
    rw [← inversion f s]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast,Finset.sum_mul,
    Finset.expect_sum_comm,← factor_eq,Finset.mul_expect]
  exact Finset.sum_congr rfl fun w _ ↦ Finset.expect_congr rfl fun s _ ↦ by ring

noncomputable def spectrum (f : Fn) := Finset.univ.filter fun w ↦ coefficient f w ≠ 0

theorem energy (f : Fn) (hf : ∀ s, |f s| ≤ 1) : (∑ w, |coefficient f w|^2) ≤ 1 := by
  have hh : (∑ w, (coefficient f w)^2) = 𝔼 s, (f s)^2 := by
    simp only [coefficient,Fintype.expect_eq_sum_div_card]
    exact SearchFiber.parseval _
  simp only [sq_abs,hh]
  refine Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_
  nlinarith [hf s,sq_abs (f s),abs_nonneg (f s)]

theorem signal_sq (χ : Dual) (T : Fin n → G) (f : Fn) (hf : ∀ s, |f s| ≤ 1) :
    ‖signal χ T f‖^2 ≤ ∑ w ∈ spectrum f, ∏ i, coin (χ (T i)) (w i) := by
  have hs : signal χ T f = ∑ w ∈ spectrum f,
      (coefficient f w : ℂ) * factor (χ ∘ T) w := by
    rw [decomposition]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro w _ hw
    have he : coefficient f w = 0 := by simpa [spectrum] using hw
    simp [he]
  rw [hs]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  refine (mul_le_of_le_one_left (by positivity) ?_).trans_eq ?_
  · exact (Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ sq_nonneg _)).trans (energy _ hf)
  simp only [factor_sq,Function.comp_apply]

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshProduct
