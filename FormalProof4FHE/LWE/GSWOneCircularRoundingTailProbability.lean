import FormalProof4FHE.LWE.GSWOneCircularCoarseRefreshSecurity

/-! # Concentration for uniform mask rounding under a fixed binary secret -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RoundingTail
open OracleComp Matrix Filter Finset
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Worst.Padding
open TFHE.NoiseBounds
open BoundedMoment

/-! ## Exponential moments for a fixed secret and uniform mask digits -/

section

variable {d q : ℕ} [NeZero q]
local notation "R" => ZMod q
local notation "Ks" => Bits d
local notation "A" => Fin d → ZMod q
variable (u : ℕ) [NeZero u]
local notation "U" => ZMod u

def step (b : Bool) (x : R) : ℤ :=
  if b then 2 * ((x.val:U).val:ℤ) + 1 - u else 0

omit [NeZero q] in
theorem reflect (x : U) : (-1-x).val + x.val + 1 = u := by
  have hx := x.val_lt
  have he : (-1:U).val = u-1 := by
    cases u with
    | zero => omega
    | succ n => exact ZMod.val_neg_one n
  rw [ZMod.val_sub (by omega : x.val ≤ (-1:U).val)]
  omega

theorem opposite (hq : u ∣ q) (b : Bool) (x : R) :
    step u b (-1-x) = -step u b x := by
  have he : ((-1-x).val:U) = -1-(x.val:U) := by
    have hc (y : R) : ZMod.castHom hq U y = (y.val:U) := by
      rw [ZMod.castHom_apply,ZMod.cast_eq_val]
    rw [← hc,map_sub,map_neg,map_one,hc]
  unfold step
  rw [he]
  have := reflect u (x.val:U)
  split <;> omega

omit [NeZero q] in
theorem bounded (b : Bool) (x : R) : |(step u b x:ℝ)| ≤ u := by
  have hh : |step u b x| ≤ (u:ℤ) := by
    have := (x.val:U).val_lt
    rw [abs_le]
    unfold step
    split <;> omega
  exact_mod_cast hh

set_option maxHeartbeats 700000 in
theorem moment_one (hq : u ∣ q) (b : Bool) (t : ℝ) :
    ∑ x : R, Real.exp (t * step u b x) ≤ (q:ℝ) * Real.exp ((t*u)^2 / 2) := by
  let F (x : R) := Real.exp (t * step u b x)
  have he : ∑ x, F x = ∑ x : R, Real.exp (-(t * step u b x)) := by
    symm
    refine Fintype.sum_equiv (Equiv.subLeft (-1:R)) _ F fun x ↦ ?_
    simp only [F,Equiv.subLeft_apply]
    rw [opposite u hq,Int.cast_neg,mul_neg]
  have hh (x : R) : Real.cosh (t * step u b x) ≤ Real.exp ((t*u)^2 / 2) := by
    refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr ?_)
    rw [mul_pow,mul_pow]
    have hb := pow_le_pow_left₀ (abs_nonneg _) (bounded u b x) 2
    rw [sq_abs] at hb
    gcongr
  have hm := sum_le_sum (s := univ) (fun x _ ↦ hh x)
  simp only [Real.cosh_eq,← sum_div,sum_add_distrib,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul] at hm
  unfold F at he
  linarith only [he,hm]

def total (s : Ks) (a : A) : ℤ := ∑ i, step u (s i) (a i)

theorem moment (hq : u ∣ q) (s : Ks) (t : ℝ) :
    (𝔼 a : A, Real.exp (t * total u s a)) ≤ Real.exp (d * ((t*u)^2/2)) := by
  let f := fun (i : Fin d) (x : R) ↦ Real.exp (t * step u (s i) x)
  have he (a : A) : Real.exp (t * total u s a) = ∏ i, f i (a i) := by
    rw [total,Int.cast_sum,mul_sum,Real.exp_sum]
  simp only [he,Fintype.expect_eq_sum_div_card,← Fintype.prod_sum f]
  rw [div_le_iff₀ (by positivity),Real.exp_nat_mul]
  refine le_trans (b := ∏ _ : Fin d, (q:ℝ) * Real.exp ((t*u)^2/2))
    (prod_le_prod₀ (fun i _ ↦ sum_nonneg fun x _ ↦ (Real.exp_pos _).le)
      (fun i _ ↦ moment_one u hq (s i) t)) ?_
  simp [mul_pow,mul_comm,ZMod.card]

end

/-! ## An explicit inverse cubic bound for centered rounding -/

section

variable {d q : ℕ} [NeZero q]
local notation "Ks" => Bits d
local notation "A" => Fin d → ZMod q
variable (u : ℕ) [NeZero u]

def bad (m : ℕ) (s : Ks) (a : A) : ℝ :=
  if (total u s a).natAbs ≤ m*u then 0 else 1

omit [NeZero q] [NeZero u] in
theorem point (m : ℕ) (s : Ks) (a : A) (t : ℝ) (ht : 0 ≤ t) :
    bad u m s a ≤ (Real.exp (t * total u s a) +
      Real.exp (-t * total u s a)) / Real.exp (t * (m*u)) := by
  unfold bad
  split
  · positivity
  next hh =>
    rw [le_div_iff₀ (by positivity),one_mul]
    have hb : (m:ℝ)*u ≤ |(total u s a:ℝ)| := by
      have hh' : (m:ℤ)*u ≤ |total u s a| := by rw [← Int.natCast_natAbs,← Int.natCast_mul]; omega
      exact_mod_cast hh'
    rcases le_total 0 (total u s a : ℝ) with hs|hs
    · rw [abs_of_nonneg hs] at hb
      exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb ht))
        (Real.exp_pos _).le
    rw [abs_of_nonpos hs] at hb
    refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_)
    rw [neg_mul,← mul_neg]
    exact mul_le_mul_of_nonneg_left hb ht

theorem tail (hq : u ∣ q) (hd : 0 < d) (m : ℕ) (s : Ks) :
    (𝔼 a : A, bad u m s a) ≤ 2 * Real.exp (-((m:ℝ)^2/(2*d))) := by
  let t : ℝ := m / (d * (u:ℝ))
  have ht : 0 ≤ t := by unfold t; positivity
  refine le_trans (expect_le_expect fun a _ ↦ point u m s a t ht) ?_
  rw [← expect_div,expect_add_distrib]
  refine le_trans (div_le_div_of_nonneg_right
    (add_le_add (moment u hq s t) (moment u hq s (-t))) (Real.exp_pos _).le) ?_
  rw [neg_mul,neg_sq,← two_mul,mul_div_assoc,← Real.exp_sub]
  apply le_of_eq
  congr 2
  unfold t
  have hu := NeZero.pos u
  field_simp
  ring

theorem small (hq : u ∣ q) (hd : 0 < d) {L m : ℕ} (hl : d < 2^L)
    (hm : 16*d*L ≤ m^2) (s : Ks) : (d:ℝ)^3 * (𝔼 a : A, bad u m s a) ≤ 1 := by
  have hr : (↑(8*L:ℕ):ℝ) ≤ (m:ℝ)^2/(2*d) := by
    rw [le_div_iff₀ (by positivity)]
    have ht : 8*L*(2*d) ≤ m^2 := by linarith only [hm]
    exact_mod_cast ht
  have hw : (d:ℝ)^3 * 2 ≤ 2^(8*L) := by
    have hh : 1 ≤ L := by by_contra! hh; rw [show L = 0 by omega,pow_zero] at hl; omega
    have h : d^3 * 2 ≤ 2^(8*L) := calc
      _ ≤ (2^L)^3 * 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hl.le _)
      _ = 2^(L*3+1) := by rw [pow_succ 2 (L*3),pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast h
  refine le_trans (mul_le_mul_of_nonneg_left (tail u hq hd m s) (by positivity)) ?_
  rw [← mul_assoc]
  have he := (Real.exp_le_exp.mpr (neg_le_neg hr)).trans (CountTails.power_bound (8*L))
  refine le_trans (mul_le_mul hw he (Real.exp_pos _).le (by positivity)) ?_
  rw [← mul_pow]
  norm_num

end

end FormalProof4FHE.LWE.GSWOneCircular.RoundingTail
