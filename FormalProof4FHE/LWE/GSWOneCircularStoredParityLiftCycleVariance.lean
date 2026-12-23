import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleUnitSIS

/-! # Smoothing by a fixed number of independent unit steps -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical


section Heat
variable {B : Type} [Fintype B] [Nonempty B]

theorem variance (f : B → ℝ) :
    (𝔼 i, (f i - (𝔼 b, f b))^2) = (𝔼 i, (f i)^2) - (𝔼 i, f i)^2 := by
  let a := 𝔼 b, f b
  have he (i : B) : (f i - a)^2 = (f i)^2 - 2*a*f i + a^2 := by ring
  change (𝔼 i, (f i - a)^2) = (𝔼 i, (f i)^2) - a^2
  simp only [he,Finset.expect_add_distrib,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty,← Finset.mul_expect]
  unfold a
  ring

theorem jensen_sq (f : B → ℝ) : (𝔼 i, f i)^2 ≤ 𝔼 i, (f i)^2 := by
  rw [← sub_nonneg,← variance]
  exact Finset.expect_nonneg (fun _ _ ↦ sq_nonneg _)

theorem two_samples (f : B → ℝ) (u v : B) :
    (f u - f v)^2 ≤ 4 * Fintype.card B * ((𝔼 i, (f i)^2) - (𝔼 i, f i)^2) := by
  let a := 𝔼 i, f i
  have h (b : B) : (f b - a)^2 ≤ (Fintype.card B:ℝ) *
      ((𝔼 i, (f i)^2) - (𝔼 i, f i)^2) := by
    rw [← variance,Fintype.expect_eq_sum_div_card,mul_div_cancel₀ _ (by positivity)]
    exact Finset.single_le_sum (f := fun i ↦ (f i - a)^2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b)
  linarith only [h u,h v,sq_nonneg (f u + f v - 2*a)]

variable {X : Type} [AddCommGroup X] (T : B → X)

noncomputable def heat (F : X → ℝ) : ℕ → X → ℝ
  | 0, x => F x
  | t+1, x => 𝔼 b, heat F t (x + T b)

theorem energy (z : B) (hz : T z = 0) (F : X → ℝ) (hf : ∀ x, |F x| ≤ 2)
    (b : B) (t : ℕ) (x : X) :
    ((t:ℝ)+1) * (heat T F t (x + T b) - heat T F t x)^2 +
      4 * Fintype.card B * (heat T F (t+1) x)^2 ≤ 16 * Fintype.card B := by
  induction t generalizing x with
  | zero =>
    have h := two_samples (fun i ↦ F (x + T i)) b z
    have he : (𝔼 i, (F (x + T i))^2) ≤ 4 :=
      Finset.expect_le Finset.univ_nonempty fun i _ ↦ by nlinarith [abs_le.mp (hf (x + T i))]
    simp only [heat,Nat.cast_zero,hz,add_zero] at h ⊢
    linarith only [h,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (Fintype.card B))]
  | succ t ih =>
    let f := fun i ↦ heat T F (t+1) (x + T i)
    let g := fun i ↦ heat T F t (x + T i + T b) - heat T F t (x + T i)
    let c := 4 * (Fintype.card B:ℝ)
    have ha : ((t:ℝ)+1) * (𝔼 i, (g i)^2) + c * (𝔼 i, (f i)^2) ≤ 16 * Fintype.card B := by
      rw [Finset.mul_expect,Finset.mul_expect,← Finset.expect_add_distrib]
      exact Finset.expect_le Finset.univ_nonempty fun i _ ↦ ih _
    have he : heat T F (t+1) (x + T b) - heat T F (t+1) x = 𝔼 i, g i := by
      rw [heat,heat,← Finset.expect_sub_distrib]
      exact Finset.expect_congr rfl fun i _ ↦ by simp only [g,add_right_comm x (T b)]
    have hb : (𝔼 i, g i)^2 ≤ c * ((𝔼 i, (f i)^2) - (𝔼 i, f i)^2) := by
      rw [← he]
      simpa only [f,hz,add_zero,c] using two_samples f b z
    rw [he,Nat.cast_succ,heat]
    change _ + c * (𝔼 i, f i)^2 ≤ _
    linarith only [hb,ha,mul_le_mul_of_nonneg_left (jensen_sq g) (by positivity : (0:ℝ) ≤ t+1)]

theorem heat_gradient (z : B) (hz : T z = 0) (F : X → ℝ) (hf : ∀ x, |F x| ≤ 2)
    (b : B) (t L : ℕ) (hl : 0 < L) (ht : 16 * Fintype.card B * L^2 ≤ t) (x : X) :
    |heat T F t (x + T b) - heat T F t x| ≤ 1 / (L:ℝ) := by
  let d := heat T F t (x + T b) - heat T F t x
  have he : ((t:ℝ)+1)*d^2 ≤ 16 * Fintype.card B :=
    (le_add_of_nonneg_right (by positivity)).trans (energy T z hz F hf b t x)
  have ht' : 16 * (Fintype.card B:ℝ) * (L:ℝ)^2 ≤ (t:ℝ) := by exact_mod_cast ht
  have hc : 16 * (Fintype.card B:ℝ) * (|d| * L)^2 ≤ 16 * (Fintype.card B:ℝ) * 1 := by
    rw [mul_pow,sq_abs]
    linarith only [mul_le_mul_of_nonneg_right ht' (sq_nonneg d),he,sq_nonneg d]
  have hh := (mul_le_mul_iff_right₀ (by positivity : 0 < 16 * (Fintype.card B:ℝ))).mp hc
  rw [le_div_iff₀ (by positivity)]
  change |d| * L ≤ (1:ℝ)
  nlinarith

end Heat

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
