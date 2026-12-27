import FormalProof4FHE.LWE.GSWOneCircularUniformMarksSecurity

/-! # A finite Chebyshev estimate for a walk stopped at a marked pair -/

open Filter
open scoped BigOperators Classical FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.WalkFilter

/-! ## A quadratic invariant for accelerated averaging -/

section

variable {A : Type} [Fintype A] [Nonempty A]
local notation "Vec" => A → ℝ

noncomputable def mass (f : Vec) := 𝔼 x, (f x)^2

noncomputable def pairing (f g : Vec) := 𝔼 x, f x * g x

def Symmetric (T : (Vec) → Vec) := ∀ f g, pairing (T f) g = pairing (T g) f

def Contracts (T : (Vec) → Vec) := ∀ f, mass (T f) ≤ mass f

omit [Nonempty A] in
theorem diff (f g : Vec) :
    mass (fun x ↦ f x - g x) = mass f - 2*pairing f g + mass g := by
  unfold mass pairing
  rw [Finset.mul_expect,← Finset.expect_sub_distrib,← Finset.expect_add_distrib]
  exact Finset.expect_congr rfl fun _ _ ↦ by ring

omit [Nonempty A] in
theorem step (f g : Vec) (a : ℝ) (ha : 0 < a)
    (hf : mass f ≤ a^2) (hg : mass (fun x ↦ g x - f x) ≤ 1) :
    mass g ≤ (a+1)^2 := by
  have ht : a * mass g ≤
      (a+1) * mass f + a*(a+1) * mass (fun x ↦ g x - f x) := by
    unfold mass
    rw [Finset.mul_expect,Finset.mul_expect,Finset.mul_expect,← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun x _ ↦ by nlinarith [sq_nonneg (a*(g x-f x) - f x)]
  apply le_of_mul_le_mul_left _ ha
  refine ht.trans ?_
  calc
    _ ≤ (a+1)*a^2 + a*(a+1) * 1 := add_le_add
      (mul_le_mul_of_nonneg_left hf (by positivity))
      (mul_le_mul_of_nonneg_left hg (by positivity))
    _ = _ := by ring

theorem mean (f : Vec) (a : ℝ) (ha : 0 ≤ a) (hf : mass f ≤ a^2) :
    |𝔼 x, f x| ≤ a := by
  have hm : (𝔼 x, f x)^2 ≤ mass f := by
    let b := 𝔼 x, f x
    have hn := Finset.expect_nonneg (s := Finset.univ) (fun x _ ↦ sq_nonneg (f x-b))
    rw [← mass, diff f (fun _ ↦ b)] at hn
    simp only [pairing,← Finset.expect_mul,mass,Finset.expect_const Finset.univ_nonempty] at hn
    dsimp [b] at hn
    unfold mass
    nlinarith
  exact le_of_sq_le_sq (by rw [sq_abs]; exact hm.trans hf) ha

end

/-! ## Growth bound under a symmetric contraction -/

section

variable {A : Type} [Fintype A] [Nonempty A]
local notation "Vec" => A → ℝ

noncomputable def sequence (T : (Vec) → Vec) : ℕ → Vec
  | 0 => fun _ ↦ 1
  | 1 => T (fun _ ↦ 1)
  | n+2 => fun x ↦ 2 * T (sequence T (n+1)) x - sequence T n x

variable {T : (A → ℝ) → A → ℝ}

noncomputable def energy (T : (Vec) → Vec) (u v : Vec) :=
  mass u - 2*pairing (T u) v + mass v

omit [Nonempty A] in
theorem advance (hs : Symmetric T) (u v : Vec) :
    energy T v (fun x ↦ 2*T v x - u x) = energy T u v := by
  rw [energy,energy,hs u v]
  unfold mass pairing
  simp only [Finset.mul_expect,← Finset.expect_sub_distrib,← Finset.expect_add_distrib]
  exact Finset.expect_congr rfl fun _ _ ↦ by ring

theorem preserved (hs : Symmetric T) (n : ℕ) :
    energy T (sequence T n) (sequence T (n+1)) ≤ 1 := by
  induction n with
  | zero =>
    rw [sequence,sequence,energy]
    simp only [mass,pairing,one_pow,Finset.expect_const Finset.univ_nonempty,← sq]
    linarith only [Finset.expect_nonneg (s := Finset.univ)
      (fun x _ ↦ sq_nonneg (T (fun _ ↦ 1) x))]
  | succ n ih =>
    rw [show sequence T (n+2) = (fun x ↦ 2*T (sequence T (n+1)) x - sequence T n x)
      from rfl,advance hs]
    exact ih

theorem residual (hs : Symmetric T) (hc : Contracts T) (n : ℕ) :
    mass (fun x ↦ sequence T (n+1) x - T (sequence T n) x) ≤ 1 := by
  have hv := preserved hs n
  unfold energy at hv
  rw [diff,show pairing (sequence T (n+1)) (T (sequence T n)) =
    pairing (T (sequence T n)) (sequence T (n+1)) by unfold pairing; simp_rw [mul_comm]]
  linarith only [hc (sequence T n),hv]

theorem bound (hs : Symmetric T) (hc : Contracts T) (n : ℕ) :
    mass (sequence T n) ≤ (n+1:ℝ)^2 := by
  induction n with
  | zero => simp [sequence,mass]
  | succ n ih =>
    rw [Nat.cast_succ]
    exact step _ _ _ (by positivity) ((hc _).trans ih) (residual hs hc n)

theorem scalar (hs : Symmetric T) (hc : Contracts T) (n : ℕ) :
    |𝔼 x, sequence T n x| ≤ (n+1:ℝ) := mean _ _ (by positivity) (bound hs hc n)

end

/-! ## Contrast between a contracting walk and one preserving constants -/

section

noncomputable def base (m : ℕ) : ℝ := 1 + 1/(m:ℝ)
noncomputable def factor (m : ℕ) := (base m + (base m)⁻¹)/2
noncomputable def normal (m n : ℕ) := (base m ^ n + ((base m)⁻¹) ^ n)/2

theorem pos (m : ℕ) : 0 < base m := by unfold base; positivity

theorem positive (m n : ℕ) : 0 < normal m n := by
  have := pos m
  unfold normal
  positivity

theorem recurrence (m n : ℕ) :
    2 * (factor m * normal m (n+1)) - normal m n = normal m (n+2) := by
  have h := (pos m).ne'
  unfold factor normal
  rw [pow_succ _ (n+1),pow_succ _ (n+1),pow_succ _ n,pow_succ _ n]
  field_simp
  ring

theorem growth {m : ℕ} (hm : 0 < m) (j : ℕ) :
    (2:ℝ)^j ≤ 2 * normal m (m*j) := by
  have h1 : 0 < (m:ℝ) := by exact_mod_cast hm
  have h2 : 2 ≤ base m ^ m := by
    refine le_trans ?_ (one_add_mul_le_pow
      (show -2 ≤ 1/(m:ℝ) by linarith [show 0 < 1/(m:ℝ) by positivity]) m)
    rw [mul_one_div_cancel h1.ne']
    norm_num
  have := pos m
  rw [normal,pow_mul]
  linarith only [pow_le_pow_left₀ (by norm_num) h2 j,
    pow_nonneg (inv_nonneg.mpr this.le) (m*j)]

theorem scale_sq {m : ℕ} (hm : 0 < m) :
    ((m:ℝ)^2 - 3) * factor m ^ 2 ≤ m^2 := by
  have hx : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h : 0 < (m:ℝ) := by linarith
  by_cases hu : (m:ℝ)^2 ≤ 3
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (sq_nonneg _)).trans (sq_nonneg _)
  have he : factor m ≤ 1 + 1/(m:ℝ)^2 := by
    unfold factor base
    rw [show 1 + 1/(m:ℝ) = (m+1:ℝ)/m by field_simp]
    field_simp
    linarith
  have hp : 0 ≤ factor m := by have := pos m; unfold factor; positivity
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp he 2) (by linarith)).trans ?_
  field_simp
  nlinarith [sq_nonneg ((m:ℝ)^2)]

end

/-! ## A test for a walk preserving all constant inputs -/

section

variable {A : Type} [Fintype A] [Nonempty A]
local notation "Vec" => A → ℝ

noncomputable def scale (m : ℕ) (T : (Vec) → Vec) (f : Vec) (x : A) := factor m * T f x

noncomputable def output (T : (Vec) → Vec) (m j : ℕ) :=
  (𝔼 x, sequence (scale m T) (m*j) x) / normal m (m*j)

noncomputable def toll (m j : ℕ) : ℝ := 2 * ((m:ℝ)*j+1) / 2^j

variable {T : (A → ℝ) → A → ℝ} {m : ℕ}

omit [Nonempty A] in
theorem scaled (hs : Symmetric T) : Symmetric (scale m T) := by
  intro f g
  unfold pairing scale
  simp only [mul_assoc,← Finset.mul_expect]
  exact congrArg (factor m * ·) (hs f g)

omit [Nonempty A] in
theorem stable (hm : 0 < m)
    (hc : ∀ f, (m:ℝ)^2 * mass (T f) ≤ ((m:ℝ)^2 - 3) * mass f) :
    Contracts (scale m T) := by
  intro f
  have hz : 0 ≤ mass f := Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  have he : mass (scale m T f) = (factor m)^2 * mass (T f) := by
    simp only [mass,scale,mul_pow,Finset.mul_expect]
  apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ)^2 by positivity)
  rw [he,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (hc f) (sq_nonneg _)).trans ?_
  rw [← mul_assoc,mul_comm ((factor m)^2)]
  exact mul_le_mul_of_nonneg_right (scale_sq hm) hz

omit [Fintype A] [Nonempty A] in
theorem empty (he : ∀ c : ℝ, T (fun _ ↦ c) = fun _ ↦ c) (m n : ℕ) :
    sequence (scale m T) n = fun _ ↦ normal m n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [sequence,normal]
  | one =>
    rw [sequence]
    funext
    simp [scale,he,factor,normal]
  | more n h0 h1 =>
    rw [sequence,h0,h1]
    funext
    simp only [scale,he,recurrence]

theorem one (he : ∀ c : ℝ, T (fun _ ↦ c) = fun _ ↦ c) (m j : ℕ) :
    output T m j = 1 := by
  rw [output,empty he,Finset.expect_const Finset.univ_nonempty,div_self (positive m _).ne']

theorem small (hm : 0 < m) (hs : Symmetric T)
    (hc : ∀ f, (m:ℝ)^2 * mass (T f) ≤ ((m:ℝ)^2 - 3) * mass f) (j : ℕ) :
    |output T m j| ≤ toll m j := by
  have h := scalar (scaled hs) (stable hm hc) (m*j)
  rw [Nat.cast_mul] at h
  rw [output,toll,abs_div,abs_of_pos (positive _ _),
    div_le_div_iff₀ (positive _ _) (by positivity)]
  refine (mul_le_mul h (growth hm j) (by positivity) (by positivity)).trans_eq ?_
  ring

end

end FormalProof4FHE.LWE.GSWOneCircular.WalkFilter
