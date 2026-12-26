import FormalProof4FHE.LWE.GSWOneCircularOperationalSecurity
import FormalProof4FHE.LWE.GSWOneCircularNativeParityFamily

/-! # Geometric decay for signed averages with a half-period sign change -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskPrecision
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open NativePublic (run bump)
open NativeHalf (after applyStep)
open NativeBias (uniform_average iid_average)

section

/-- Average over one more independent fair increment. -/
noncomputable def smooth : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, x => f x
  | m+1, f, x => (smooth m f x + smooth m f (x+1)) / 2

def OddShift (T : ℕ) (f : ℕ → ℝ) := ∀ x, f (x+T) = -f x

variable {T m : ℕ} {f : ℕ → ℝ} {B : ℝ}

theorem smooth_add (u v : ℕ) (f : ℕ → ℝ) :
    smooth (u+v) f = smooth u (smooth v f) := by
  induction u with
  | zero => funext x; simp [smooth]
  | succ u ih => funext x; simp only [Nat.succ_add,smooth,ih]

theorem smooth_bound (h : ∀ x, |f x| ≤ B) (m x : ℕ) : |smooth m f x| ≤ B := by
  induction m generalizing x with
  | zero => exact h x
  | succ m ih =>
    rw [smooth,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_add_le (smooth m f x) (smooth m f (x+1)),ih x,ih (x+1)]

theorem OddShift.smooth (h : OddShift T f) (m : ℕ) : OddShift T (smooth m f) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    intro x
    simp only [MaskPrecision.smooth,add_right_comm x T,ih _]
    ring

/-- Each averaging step trades a drop of the squared value for control
of the difference at two neighboring points. -/
theorem energy (h : ∀ x, |f x| ≤ B) (m x : ℕ) :
    (smooth (m+1) f x)^2 + (m+1:ℝ)*((smooth m f x - smooth m f (x+1))/2)^2 ≤ B^2 := by
  induction m generalizing x with
  | zero =>
    have hh (j : ℕ) : f j ^ 2 ≤ B^2 := by
      simpa using pow_le_pow_left₀ (abs_nonneg (f j)) (h j) 2
    simp only [smooth,Nat.cast_zero]
    linarith only [hh x,hh (x+1)]
  | succ m ih =>
    have h₀ := ih x
    have h₁ := ih (x+1)
    simp only [smooth,Nat.cast_succ] at h₀ h₁ ⊢
    linarith only [h₀,h₁,mul_nonneg (by positivity : 0 ≤ (m:ℝ)+1)
      (sq_nonneg (smooth m f x - 2*smooth m f (x+1) + smooth m f (x+1+1)))]

theorem slope (h : ∀ x, |f x| ≤ B) (T x : ℕ) :
    (T:ℝ) * |smooth (4*T^2) f x - smooth (4*T^2) f (x+1)| ≤ B := by
  have hb := (abs_nonneg _).trans (h 0)
  apply le_of_sq_le_sq _ hb
  rw [mul_pow,sq_abs]
  have h₀ := energy h (4*T^2) x
  push_cast at h₀
  linarith only [h₀,sq_nonneg (smooth (4*T^2+1) f x),
    sq_nonneg (smooth (4*T^2) f x - smooth (4*T^2) f (x+1))]

theorem halve (ht : 0 < T) (ho : OddShift T f) (h : ∀ x, |f x| ≤ B) (x : ℕ) :
    |smooth (4*T^2) f x| ≤ B/2 := by
  let g := smooth (4*T^2) f
  have hh (r : ℕ) : (T:ℝ) * |g x - g (x+r)| ≤ r*B := by
    induction r with
    | zero => simp
    | succ r ih =>
      refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (g (x+r)) _) (Nat.cast_nonneg T)).trans ?_
      rw [mul_add,← add_assoc x r 1,Nat.cast_succ,add_mul,one_mul]
      exact add_le_add ih (slope h T (x+r))
  have hy := (le_of_mul_le_mul_left (hh T) (by positivity : (0:ℝ) < T))
  change |g x| ≤ _
  rw [show g (x+T) = -g x from ho.smooth _ _,sub_neg_eq_add,← two_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)] at hy
  linarith

theorem decay (ht : 0 < T) (ho : OddShift T f) (h : ∀ x, |f x| ≤ 1) {k : ℕ}
    (hm : k * (4*T^2) ≤ m) (x : ℕ) : |smooth m f x| ≤ (1/2:ℝ)^k := by
  induction k generalizing m x with
  | zero => rw [pow_zero]; exact smooth_bound h m x
  | succ k ih =>
    rw [Nat.succ_mul] at hm
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show 4*T^2 ≤ m by omega)
    rw [hr,smooth_add,pow_succ _ k,mul_one_div]
    exact halve ht (ho.smooth _) (ih (m := r) (by omega)) x

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskPrecision
