import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From an average over translations to one prescribed increment -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HiddenStep
open Finset

/-! ## Bounding any chosen increment by one averaged change -/

section

variable {G U : Type} [AddCommMonoid G] [Fintype G]
variable (f : G → ℝ) (step : U → G) (u : U) {δ : ℝ}

noncomputable def peak (n : ℕ) : ℝ :=
  univ.sup' univ_nonempty fun x ↦ |f (x + n • step u) - f x|

theorem le_peak (n : ℕ) (x : G) : |f (x + n • step u) - f x| ≤ peak f step u n :=
  le_sup' (fun y ↦ |f (y + n • step u) - f y|) (mem_univ x)

theorem peak_zero : peak f step u 0 = 0 := by
  simp [peak]

theorem peak_bound (hb : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (n : ℕ) : peak f step u n ≤ 1 := by
  apply sup'_le
  intro x _
  exact abs_sub_le_iff.mpr ⟨by linarith [(hb x).1,(hb (x+n • step u)).2],
    by linarith [(hb x).2,(hb (x+n • step u)).1]⟩

variable [Fintype U] [Nonempty U]

/-- The step is uniform and its index is not disclosed. The absolute value
is outside the average. The same bound is required at every translation. -/
def Stable (δ : ℝ) : Prop :=
  ∀ x, |f x - 𝔼 v, f (x + step v)| ≤ δ

/-- Two endpoints move by the same random step. At a point of maximum
separation the total loss, summed over the individual steps, is small. -/
theorem couple (h : Stable f step δ) (n : ℕ) (x : G)
    (hx : peak f step u n = |f (x + n • step u) - f x|) :
    2 * peak f step u n ≤
      |(f (x + n • step u) - f x) +
        (f (x + step u + n • step u) - f (x + step u))| +
        (Fintype.card U:ℝ) * (2*δ) := by
  let g (y : G) := f (y + n • step u) - f y
  let M := peak f step u n
  have he : |g x - 𝔼 v, g (x + step v)| ≤ 2*δ := by
    have ha := h (x + n • step u)
    have hb := h x
    simp only [g,expect_sub_distrib,show ∀ v, x + step v + n • step u =
      x + n • step u + step v from fun v ↦ add_right_comm _ _ _]
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (by linarith only [ha,hb])
  have he' : 2*M - 𝔼 v, |g x + g (x+step v)| ≤ 2*δ := by
    have ht := (abs_sub_abs_le_abs_sub (2*g x) (𝔼 v, (g x + g (x+step v))))
    rw [expect_add_distrib,expect_const univ_nonempty,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num),
      show 2*g x - (g x + 𝔼 v, g (x + step v)) = g x - 𝔼 v, g (x + step v) by ring] at ht
    have hs := abs_expect_le univ (fun v ↦ g x + g (x+step v))
    rw [expect_add_distrib,expect_const univ_nonempty] at hs
    change M = |g x| at hx
    linarith only [ht,he,hs,hx]
  let loss (v : U) := 2*M - |g x + g (x + step v)|
  have hp (v : U) : 0 ≤ loss v := by
    apply sub_nonneg.mpr
    exact (abs_add_le _ _).trans ((add_le_add (le_peak f step u n x)
      (le_peak f step u n (x+step v))).trans_eq (two_mul M).symm)
  have hl : loss u ≤ (Fintype.card U:ℝ) * (2*δ) := by
    refine (single_le_sum (f := loss) (fun v _ ↦ hp v) (mem_univ u)).trans ?_
    rw [← card_mul_expect,card_univ]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simpa only [loss,expect_sub_distrib,expect_const univ_nonempty] using he'
  exact sub_le_iff_le_add'.mp hl

theorem curvature (h : Stable f step δ) (n : ℕ) :
    2 * peak f step u (n+1) ≤ peak f step u (n+2) + peak f step u n +
      (Fintype.card U:ℝ) * (2*δ) := by
  obtain ⟨x,_,hx⟩ := exists_mem_eq_sup' univ_nonempty
    (fun x ↦ |f (x + (n+1) • step u) - f x|)
  refine (couple f step u h (n+1) x hx).trans (add_le_add_left ?_ _)
  have ht : f (x + (n+1) • step u) - f x +
      (f (x + step u + (n+1) • step u) - f (x + step u)) =
      (f (x + (n+2) • step u) - f x) +
      (f (x + step u + n • step u) - f (x + step u)) := by
    rw [show x + step u + (n+1) • step u = x + (n+2) • step u by
      rw [succ_nsmul' (step u) (n+1),← add_assoc],
      show x + step u + n • step u = x + (n+1) • step u by rw [succ_nsmul',← add_assoc]]
    ring
  rw [ht]
  exact (abs_add_le _ _).trans (add_le_add (le_peak f step u (n+2) x)
    (le_peak f step u n (x+step u)))

end

/-! ## A square-root bound for a prescribed increment -/

section

variable {G U : Type} [AddCommMonoid G] [Fintype G] [Fintype U] [Nonempty U]
variable (f : G → ℝ) (step : U → G) (u : U) {δ : ℝ}

theorem slope (h : Stable f step δ) (n : ℕ) :
    peak f step u 1 - (n:ℝ) * Fintype.card U * (2*δ) ≤
      peak f step u (n+1) - peak f step u n := by
  induction n with
  | zero => simp [peak_zero]
  | succ n ih =>
    have hc := curvature f step u h n
    push_cast
    linarith only [hc,ih]

theorem accumulated (h : Stable f step δ) (n : ℕ) :
    (n:ℝ) * peak f step u 1 - n * ((n:ℝ)-1) * Fintype.card U * δ ≤
      peak f step u n := by
  induction n with
  | zero => simp [peak_zero]
  | succ n ih =>
    push_cast
    linarith only [ih,slope f step u h n]

/-- If the maximum single-step gap is positive, take enough steps for the
linear term to reach two. The total gap itself can never exceed one. -/
theorem square (h : Stable f step δ) (hb : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (peak f step u 1)^2 ≤ 4 * Fintype.card U * δ := by
  let b := peak f step u 1
  let a := (Fintype.card U:ℝ) * δ
  have hd : 0 ≤ δ := (abs_nonneg _).trans (h 0)
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hd
  have hn : 0 ≤ b := (abs_nonneg _).trans (le_peak f step u 1 0)
  rcases hn.eq_or_lt with hz|hp
  · change b^2 ≤ _
    rw [← hz]
    norm_num
    positivity
  let n := ⌈2/b⌉₊
  have hl : 2 ≤ (n:ℝ)*b := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hu : ((n:ℝ)-1)*b ≤ 2 := by
    apply (le_div_iff₀ hp).mp
    exact (sub_le_iff_le_add).mpr (Nat.ceil_lt_add_one (by positivity)).le
  have ht : (n:ℝ)*b - (n:ℝ)*((n:ℝ)-1)*a ≤ 1 := by
    unfold a b
    rw [← mul_assoc]
    exact (accumulated f step u h n).trans (peak_bound f step u hb n)
  have hs : b ≤ 2*((n:ℝ)-1)*a := by
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by
      by_contra! hn
      linarith only [hl,mul_nonpos_of_nonpos_of_nonneg hn hp.le])
    linarith only [ht,hl]
  change b^2 ≤ _
  have ht' := mul_le_mul_of_nonneg_left hs hp.le
  have hu' := mul_le_mul_of_nonneg_right hu ha
  unfold a at ht' hu'
  linarith only [ht',hu']

theorem increment (h : Stable f step δ) (hb : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (x : G) :
    |f x - f (x + step u)| ≤ Real.sqrt (4 * Fintype.card U * δ) := by
  rw [abs_sub_comm]
  have ht := le_peak f step u 1 x
  rw [one_smul] at ht
  exact ht.trans (Real.le_sqrt_of_sq_le (square f step u h hb))

end

end FormalProof4FHE.LWE.GSWOneCircular.HiddenStep
