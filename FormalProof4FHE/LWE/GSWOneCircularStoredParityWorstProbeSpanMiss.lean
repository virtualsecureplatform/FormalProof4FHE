import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanParity

/-! # Probability that independent probes miss a parity -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {n m r t : ℕ}
local notation "B" i:arg => Prediction.Bits i

open Correction.Affine.Digits.BinaryTemplates (product)

noncomputable def avoid (q : B r → Bool) (X : Fin t → B r) : ℝ :=
  if ∀ i, q (X i) = false then 1 else 0

theorem avoid_mean (q : B r → Bool) :
    (𝔼 X : Fin t → B r, avoid q X) = (1 - Degree.mass q)^t := by
  have he (X : Fin t → B r) : avoid q X = ∏ i, (1 - Degree.bit (q (X i))) := by
    unfold avoid
    split
    next h => simp [h,Degree.bit]
    next h =>
      push Not at h
      obtain ⟨i,hi⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi,Degree.bit])).symm
  simp_rw [he]
  rw [product (fun _ : Fin t ↦ fun y ↦ 1 - Degree.bit (q y))]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty,Degree.mass]

theorem miss_decay {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (a : ℕ) (ha : 1 ≤ (a:ℝ)*p) :
    (1-p)^a ≤ 1/2 := by
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ p by linarith) a
  have he : (1-p)^a * (1+p)^a ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg p])
  nlinarith [mul_le_mul_of_nonneg_left (show 2 ≤ (1+p)^a by linarith)
    (pow_nonneg (sub_nonneg.mpr hu) a)]

theorem mass_bounds (q : B r → Bool) : 0 ≤ Degree.mass q ∧ Degree.mass q ≤ 1 := by
  constructor
  · exact Finset.expect_nonneg fun x _ ↦ by unfold Degree.bit; split <;> norm_num
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  unfold Degree.bit
  split <;> norm_num

theorem rare_miss (q : B r → Bool) (a m : ℕ) (ha : 1 ≤ (a:ℝ)*Degree.mass q) :
    (𝔼 X : Fin (a*m) → B r, avoid q X) ≤ (1/2:ℝ)^m := by
  rw [avoid_mean,pow_mul]
  obtain ⟨hp,hu⟩ := mass_bounds q
  exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hu) _) (miss_decay hp hu a ha) _

theorem coin_parity (x : B t) (hx : x ≠ origin t) :
    (𝔼 c : B t, if form c x = false then (1:ℝ) else 0) = 1/2 := by
  have he (c : B t) : (if form c x = false then (1:ℝ) else 0) =
      ((character (form c x) : ℝ) + 1)/2 := by
    cases form c x <;> norm_num [character]
  have hz : (∑ c : B t, (character (form c x) : ℝ)) = 0 := by
    exact_mod_cast ((orthogonal x).trans (ite_eq_right hx))
  simp_rw [he]
  rw [Fintype.expect_eq_sum_div_card,← Finset.sum_div,Finset.sum_add_distrib,hz]
  simp only [zero_add,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  field_simp

noncomputable def miss (q : B r → Bool) (X : Fin t → B r) (C : Fin m → B t) : ℝ :=
  if ∀ j, form (C j) (q ∘ X) = false then 1 else 0

theorem miss_fixed (q : B r → Bool) (X : Fin t → B r) :
    (𝔼 C : Fin m → B t, miss q X C) ≤ avoid q X + (1/2:ℝ)^m := by
  unfold avoid
  split
  next h =>
    apply Finset.expect_le Finset.univ_nonempty
    intro C _
    unfold miss
    split <;> linarith [show 0 ≤ (1/2:ℝ)^m by positivity]
  next h =>
    have hn : q ∘ X ≠ origin t := fun he ↦ h fun i ↦ congrFun he i
    have he (C : Fin m → B t) : miss q X C =
        ∏ j, (if form (C j) (q ∘ X) = false then (1:ℝ) else 0) := by
      unfold miss
      split
      next hh => simp [hh]
      next hh =>
        push Not at hh
        obtain ⟨j,hj⟩ := hh
        exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm
    simp_rw [he]
    rw [product (fun _ : Fin m ↦ fun c ↦ if form c (q ∘ X) = false then (1:ℝ) else 0)]
    simp only [coin_parity _ hn,Finset.prod_const,Finset.card_univ,Fintype.card_fin,zero_add,le_refl]

theorem miss_average (q : B r → Bool) (a m : ℕ) (ha : 1 ≤ (a:ℝ)*Degree.mass q) :
    (𝔼 X : Fin (a*m) → B r, 𝔼 C : Fin m → B (a*m), miss q X C) ≤
      (1/2:ℝ)^m + (1/2:ℝ)^m := by
  refine (Finset.expect_le_expect fun X _ ↦ miss_fixed (m := m) q X).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add (rare_miss q a m ha) le_rfl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
