import FormalProof4FHE.LWE.GSWOneCircularNativeLiftSecurity

/-! # Exponential moments for sums of quadratic functions of signs -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeBalance
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open NativeShort (ratio put split_sum)

/-! ## Exponential moments for a random signed sum -/

section

def sign (b : Bool) : ℝ := if b then -1 else 1

theorem sign_xor (x y : Bool) : sign (x ^^ y) = sign x * sign y := by
  cases x <;> cases y <;> norm_num [sign]

theorem sign_sq (x : Bool) : sign x * sign x = 1 := by
  cases x <;> norm_num [sign]

def walk {d : ℕ} (u : Bits d) : ℝ := ∑ j, sign (u j)

theorem walk_put {d : ℕ} (u : Bits d) (b : Bool) :
    walk (put b u) = sign b + walk u := by
  simp [walk,Fin.sum_univ_succ,put]

theorem mean_put {d : ℕ} (f : Bits (d+1) → ℝ) :
    (𝔼 u, f u) = 𝔼 v : Bits d, (f (put true v) + f (put false v))/2 := by
  simp only [Fintype.expect_eq_sum_div_card,← Finset.sum_div,Finset.sum_add_distrib]
  rw [split_sum f,Fintype.sum_bool]
  simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,
    Nat.cast_ofNat,pow_succ,Nat.cast_mul]
  ring

theorem pair_exp (t x : ℝ) (ht : 0 ≤ t) (hl : 0 < 1-2*t) :
    (Real.exp (t*(x-1)^2) + Real.exp (t*(x+1)^2))/2 ≤
      Real.exp t * Real.exp (t/(1-2*t) * x^2) := by
  calc
    _ = Real.exp (t+t*x^2) * Real.cosh (2*t*x) := by
      rw [Real.cosh_eq,← mul_div_assoc,mul_add,← Real.exp_add,← Real.exp_add]
      congr 1
      rw [add_comm]
      ring_nf
    _ ≤ Real.exp (t+t*x^2) * Real.exp ((2*t*x)^2/2) :=
      mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      have h : t + 2*t^2 ≤ t/(1-2*t) := by
        rw [le_div_iff₀ hl]
        nlinarith [show 0 ≤ t^3 by positivity]
      linarith [mul_le_mul_of_nonneg_right h (sq_nonneg x)]

end

/-! ## Bounding the exponential moment of a shifted square -/

section

theorem square_exp (d : ℕ) (t x : ℝ) (ht : 0 ≤ t) (hl : 0 < 1-2*d*t) :
    (𝔼 u : Bits d, Real.exp (t*(x+walk u)^2)) ≤
      Real.exp ((x^2+d) * (t/(1-2*d*t))) := by
  induction d generalizing t with
  | zero =>
    simp [walk,mul_comm]
  | succ d ih =>
    rw [Nat.cast_succ] at hl ⊢
    have h₁ : 0 < 1-2*t := by nlinarith [show 0 ≤ (d:ℝ)*t by positivity]
    have h₂ : 0 < 1-2*d*(t/(1-2*t)) := by
      rw [← mul_div_assoc,sub_pos,div_lt_iff₀ h₁]
      linarith
    have h₃ : t/(1-2*t) / (1-2*d*(t/(1-2*t))) = t/(1-2*(d+1)*t) := by
      rw [div_eq_div_iff h₂.ne' hl.ne']
      linear_combination div_mul_cancel₀ t h₁.ne'
    rw [mean_put]
    calc
      _ ≤ 𝔼 u : Bits d, Real.exp t * Real.exp (t/(1-2*t)*(x+walk u)^2) := by
        refine Finset.expect_le_expect fun u _ ↦ ?_
        rw [walk_put,walk_put,show x+(sign true + walk u) = x+walk u-1 by
          simp [sign]; ring,show x+(sign false + walk u) = x+walk u+1 by
          simp [sign]; ring]
        exact pair_exp _ _ ht h₁
      _ ≤ Real.exp t * Real.exp ((x^2+d) * (t/(1-2*t) / (1-2*d*(t/(1-2*t))))) := by
        rw [← Finset.mul_expect]
        exact mul_le_mul_of_nonneg_left (ih _ (div_nonneg ht h₁.le) h₂) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [h₃,← Real.exp_add,Real.exp_le_exp]
        have h : t ≤ t / (1-2*(d+1)*t) := by
          rw [le_div_iff₀ hl]
          nlinarith [show 0 ≤ (d:ℝ)*t^2 by positivity]
        linarith

end

/-! ## A quadratic in the signed sum with its diagonal corrected -/

section

def part {d : ℕ} (u : Bits d) := (walk u)^2 - d + 3*walk u + 1

theorem exponent (d t : ℝ) (hd : 0 ≤ d) (ht : 0 ≤ t) (hp : 4*d*t ≤ 1) :
    -t*(d+5/4) + ((3/2)^2+d) * (t/(1-2*d*t)) ≤ 2*t+4*(d+1)^2*t^2 := by
  have h : 1/2 ≤ 1-2*d*t := by linarith
  have h' : 0 < 1-2*d*t := by linarith
  calc
    _ = (t+2*d*(d+5/4)*t^2)/(1-2*d*t) := by
      rw [← mul_div_assoc,add_div' _ _ _ h'.ne']
      ring
    _ ≤ _ := by
      rw [div_le_iff₀ h']
      apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
      nlinarith [show 0 ≤ d*t^2 by positivity]

theorem part_exp (d : ℕ) (t : ℝ) (ht : 0 ≤ t) (hp : 4*d*t ≤ 1) :
    (𝔼 u : Bits d, Real.exp (t*part u)) ≤ Real.exp (2*t+4*(d+1)^2*t^2) := by
  have h (u : Bits d) : t*part u = -t*(d+5/4) + t*(3/2+walk u)^2 := by
    unfold part
    ring
  simp only [h,Real.exp_add (-t*(d+5/4)),← Finset.mul_expect]
  refine le_trans (mul_le_mul_of_nonneg_left (square_exp d t (3/2) ht (by linarith))
    (Real.exp_pos _).le) ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  exact exponent d t (by positivity) ht hp

end

/-! ## Independent groups of signs -/

section

theorem mean_prod {I : Type} [Fintype I] (f : I → ℝ) (b : ℕ) :
    (𝔼 u : Fin b → I, ∏ i, f (u i)) = (𝔼 i, f i)^b := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    ← Fintype.prod_sum (κ := fun _ : Fin b ↦ I) (fun _ ↦ f)]
  simp [div_pow]

def total {b d : ℕ} (u : Fin b → Bits d) := ∑ i, part (u i)

def cost (b d : ℕ) (t : ℝ) := b*(2*t+4*(d+1)^2*t^2)

theorem total_exp (b d : ℕ) (t : ℝ) (ht : 0 ≤ t) (hp : 4*d*t ≤ 1) :
    (𝔼 u : Fin b → Bits d, Real.exp (t*total u)) ≤ Real.exp (cost b d t) := by
  simp only [total,Finset.mul_sum,Real.exp_sum]
  rw [mean_prod (fun v ↦ Real.exp (t*part v)),cost,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Finset.expect_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    (part_exp d t ht hp) b

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeBalance
