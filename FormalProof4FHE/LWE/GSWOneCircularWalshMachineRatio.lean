import FormalProof4FHE.LWE.GSWOneCircularWalshBandSecurity

/-! # A mean contraction factor common to all short cycles -/

open scoped BigOperators Classical ComplexConjugate
namespace FormalProof4FHE.LWE.GSWOneCircular.WalshMachine

open Prediction
open Parity (combine)
open WalshProduct

open OracleComp BoundedMoment
open scoped FormalProof4FHE ENNReal
open Filter
open LeftoverHash (binarySubsetSum)
open Finset

/-! ## A geometric sum for detecting a small power near one -/

section

variable {n w j t : ℕ} {S : Type} [Fintype S] {G : Type} [AddCommGroup G] [Fintype G]

noncomputable def series (t : ℕ) (z : ℂ) := ∑ k ∈ range t, z^k

theorem power {z : ℂ} (hz : ‖z‖ = 1) (t : ℕ) :
    ‖1-z^t‖ ≤ t * ‖1-z‖ := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (z^k) _).trans (add_le_add ih ?_)
    rw [pow_succ,← mul_one_sub,norm_mul,norm_pow,hz,one_pow,one_mul]

theorem near {z : ℂ} (hz : ‖z‖ = 1) (t : ℕ) :
    ‖(t:ℂ) - series t z‖ ≤ (t:ℝ)^2 * ‖1-z‖ := by
  have he : (t:ℂ) - series t z = ∑ k ∈ range t, (1-z^k) := by
    rw [sum_sub_distrib]
    simp [series]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range t, t * ‖1-z‖ := by
      refine sum_le_sum fun k hk ↦ (power hz k).trans ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hk).le) (norm_nonneg _)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc,sq]

theorem series_bound {z : ℂ} (hz : ‖z‖ = 1) (t : ℕ) :
    (t:ℝ)^2 ≤ 2*‖series t z‖^2 + 2*(t:ℝ)^4*‖1-z‖^2 := by
  have h : (t:ℝ) ≤ ‖series t z‖ + (t:ℝ)^2*‖1-z‖ := by
    simpa [add_comm] using (norm_le_norm_sub_add (t:ℂ) (series t z)).trans
      (add_le_add (near hz t) (le_refl _))
  nlinarith only [pow_le_pow_left₀ (by positivity) h 2,
    sq_nonneg (‖series t z‖ - (t:ℝ)^2*‖1-z‖)]

end

/-! ## The exact mean of the squared geometric sum -/

section

variable {n w j t : ℕ} {S : Type} [Fintype S] {G : Type} [AddCommGroup G] [Fintype G]
local notation "Dual" => AddChar G ℂ

theorem pair_mean (χ : Dual) {a b : ℕ} (ha : a < addOrderOf χ)
    (hb : b < addOrderOf χ) :
    (𝔼 x, χ x ^ a * conj (χ x)^b) = if a = b then 1 else 0 := by
  by_cases he : a ≤ b
  · simpa [sign] using moment_term hb false a (by omega)
  rw [ite_eq_right (show a ≠ b by omega)]
  have h := orthogonal ha (j := b) (by omega) (by omega)
  rw [Fintype.expect_eq_sum_div_card] at h ⊢
  apply_fun conj at h
  simpa [map_div₀,map_sum,map_pow,mul_comm] using h

theorem series_mean (χ : Dual) (hj : 0 < j) (ho : j*t < addOrderOf χ) :
    (𝔼 x, ‖series t (χ x ^ j)‖^2) = t := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_expect]
  simp only [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,series,map_sum,map_pow,
    ← pow_mul,Finset.sum_mul,Finset.mul_sum,Finset.expect_sum_comm]
  have he (a b : ℕ) (ha : a ∈ range t) (hb : b ∈ range t) :
      (𝔼 x, χ x^(j*a) * conj (χ x)^(j*b)) = if a = b then 1 else 0 := by
    rw [pair_mean χ ((Nat.mul_le_mul_left j (mem_range.mp ha).le).trans_lt ho)
      ((Nat.mul_le_mul_left j (mem_range.mp hb).le).trans_lt ho)]
    simp only [Nat.mul_right_inj hj.ne']
  rw [show ((t:ℝ):ℂ) = ∑ _ ∈ range t, (1:ℂ) by simp]
  apply sum_congr rfl
  intro a ha
  rw [sum_congr rfl (fun b hb ↦ he b a hb ha)]
  simp [ha]

end

/-! ## A state-count bound uniform over choices of permutations -/

section

variable {n w j t : ℕ} {S : Type} [Fintype S] {G : Type} [AddCommGroup G] [Fintype G]
local notation "Dual" => AddChar G ℂ

/-- One common estimate for every possible cycle length up to w. -/
noncomputable def weight (w : ℕ) (z : ℂ) : ℝ :=
  ∑ i ∈ range w, ‖series (4*w) (z^(i+1))‖^2

noncomputable def ratio (w : ℕ) (z : ℂ) : ℝ :=
  1 - ((4*w:ℝ)^2 - 2 * weight w z)/(8*(4*w:ℝ)^4*w^2)

theorem weight_bound {z : ℂ} (hz : ‖z‖ = 1) (hp : 0 < j) (hj : j ≤ w) :
    (4*w:ℝ)^2 - 2*weight w z ≤ 2*(4*w:ℝ)^4*‖1-z^j‖^2 := by
  have h := series_bound (z := z^j) (by rw [norm_pow,hz,one_pow]) (4*w)
  push_cast at h
  have he : ‖series (4*w) (z^j)‖^2 ≤ weight w z := by
    cases j with
    | zero => omega
    | succ a =>
      exact single_le_sum (a := a) (f := fun i ↦ ‖series (4*w) (z^(i+1))‖^2)
        (fun _ _ ↦ sq_nonneg _) (mem_range.mpr (by omega))
  linarith

theorem ratio_nonneg (hw : 0 < w) (z : ℂ) : 0 ≤ ratio w z := by
  have hp : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hu : (w:ℝ)^2 ≤ w^6 := pow_le_pow_right₀ hp (by decide)
  have hh : 0 ≤ weight w z := sum_nonneg (fun _ _ ↦ sq_nonneg _)
  rw [ratio,sub_nonneg,div_le_iff₀ (by positivity)]
  nlinarith only [hu,hh,sq_nonneg (w:ℝ)]

theorem weight_mean (χ : Dual) (ho : w*(4*w) < addOrderOf χ) :
    (𝔼 x, weight w (χ x)) = w * (4*w:ℝ) := by
  unfold weight
  rw [Finset.expect_sum_comm]
  have he (i : ℕ) (hi : i ∈ range w) :
      (𝔼 x, ‖series (4*w) (χ x ^ (i+1))‖^2) = ((4*w:ℕ):ℝ) :=
    series_mean _ (Nat.succ_pos _) ((Nat.mul_le_mul_right _ (mem_range.mp hi)).trans_lt ho)
  rw [sum_congr rfl he]
  simp

theorem ratio_mean (χ : Dual) (hw : 0 < w) (ho : w*(4*w) < addOrderOf χ) :
    (𝔼 x, ratio w (χ x)) = 1 - 1/(256*(w:ℝ)^4) := by
  simp only [ratio,Finset.expect_sub_distrib,← Finset.expect_div,← Finset.mul_expect,
    expect_const univ_nonempty,weight_mean χ ho]
  have hp : (w:ℝ) ≠ 0 := by positivity
  field_simp
  ring

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshMachine
