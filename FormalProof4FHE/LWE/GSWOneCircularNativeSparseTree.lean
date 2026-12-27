import FormalProof4FHE.LWE.GSWOneCircularNativeSparseMoment

/-! # Two-way communication and the weight of a branch -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeSparse
open Prediction NativeMoment
open NativeCube (Balanced)
open LeftoverHash (binarySubsetSum)
open NativeLevel (Fit flag column density density_nonneg Estimate estimate_two)

section

variable {m l : ℕ} {C : ℝ}

theorem root_bound (hm : 0 < m) (hl : l ≤ m) (hc : 0 ≤ C) {p x : ℝ} (hp : 0 ≤ p)
    (hx : |x|^m ≤ C * p^(m-l)) :
    |x| ≤ C ^ ((m:ℝ)⁻¹) * p ^ (1 - (l:ℝ)/m) := by
  apply le_of_pow_le_pow_left₀ hm.ne' (by positivity)
  rw [mul_pow,Real.rpow_inv_natCast_pow hc hm.ne',← Real.rpow_mul_natCast hp,sub_mul,one_mul,
    div_mul_cancel₀ _ (by positivity : (m:ℝ) ≠ 0),← Nat.cast_sub hl,Real.rpow_natCast]
  exact hx

theorem children (hm : 0 < m) (hl : l ≤ m) (hc : 0 ≤ C) {p q x y : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : |x|^m ≤ C * p^(m-l)) (hy : |y|^m ≤ C * q^(m-l)) :
    |x+y|^m ≤ (2:ℝ)^l * C * (p+q)^(m-l) := by
  let s := (l:ℝ)/m
  have h₀ : 0 ≤ s := by unfold s; positivity
  have h₁ : s ≤ 1 := (div_le_one (by positivity : (0:ℝ) < m)).mpr (by exact_mod_cast hl)
  have h₂ : |x+y| ≤ C^((m:ℝ)⁻¹) * (2^s * (p+q)^(1-s)) := by
    refine (abs_add_le x y).trans ?_
    refine (add_le_add (root_bound hm hl hc hp hx) (root_bound hm hl hc hq hy)).trans ?_
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [sub_sub_cancel] using NativeLevel.pair_bound
      (sub_nonneg.mpr h₁) (sub_le_self (1:ℝ) h₀) hp hq
  refine (pow_le_pow_left₀ (abs_nonneg _) h₂ m).trans ?_
  have he : s*(m:ℝ) = l := div_mul_cancel₀ _ (by positivity)
  rw [mul_pow,Real.rpow_inv_natCast_pow hc hm.ne',mul_pow,
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),he,Real.rpow_natCast,
    ← Real.rpow_mul_natCast (by positivity : 0 ≤ p+q),sub_mul,one_mul,he,← Nat.cast_sub hl,
    Real.rpow_natCast,mul_left_comm,mul_assoc]

variable {X Y : Type} {a b : ℕ}

/-- The parties hold x and y respectively. A left message costs one
unit per bit. A right message costs a units per bit. The leaf may
multiply two private bounded functions. -/
inductive Tree (a : ℕ) : ℕ → (X → Y → ℝ) → Prop where
  | leaf {b : ℕ} (p : X → ℝ) (q : Y → ℝ) (hp : ∀ x, |p x| ≤ 1) (hq : ∀ y, |q y| ≤ 1) :
      Tree a b (fun x y ↦ p x * q y)
  | left {b : ℕ} {F G} (t : X → Bool) (u : Tree a b F) (v : Tree a b G) :
      Tree a (b+1) (fun x y ↦ if t x then F x y else G x y)
  | right {b : ℕ} {F G} (t : Y → Bool) (u : Tree a b F) (v : Tree a b G) :
      Tree a (b+a) (fun x y ↦ if t y then F x y else G x y)

theorem Tree.pull {P Q : Type} {F : X → Y → ℝ} (h : Tree a b F)
    (f : P → X) (g : Q → Y) : Tree a b (fun x y ↦ F (f x) (g y)) := by
  induction h with
  | leaf p q hp hq =>
    exact .leaf (p ∘ f) (q ∘ g) (fun _ ↦ hp _) (fun _ ↦ hq _)
  | left t _ _ hu hv => exact .left (t ∘ f) hu hv
  | right t _ _ hu hv => exact .right (t ∘ g) hu hv

def branch (L : X → Prop) (t : X → Bool) (d : Bool) (x : X) := L x ∧ t x = d

theorem halves [Fintype X] (L : X → Prop) (t : X → Bool) :
    density (branch L t true) + density (branch L t false) = density L := by
  rw [density,density,density,← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro x _
  cases h : t x <;> simp [flag,branch,h]

end

/-! ## The contribution of one communication transcript -/

section

variable {n r a m : ℕ} {δ d C : ℝ} {I : Type} [Fintype I]
variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Rows" => Fin n → G
local notation "K" => (Fintype.card G : ℝ)

local notation "fn" => Bits n → G → ℝ
local notation "pt" => (Fin n → G) → Bits n → ℝ
local notation "M" => 2^r
local notation "H" => K^(M-1) * (2/(2:ℝ)^a)^n

noncomputable def rect (f : fn) (L : (Rows) → Prop) (R : Bits n → Prop) (P : pt) :=
  𝔼 T, 𝔼 x, flag (L T) * flag (R x) * f x (-binarySubsetSum T x) * P T x

theorem flag_bound (p : Prop) : |flag p| ≤ 1 := by unfold flag; split <;> norm_num

omit [AddCommGroup G] in
theorem protect (hr : 0 < r) (L : (Rows) → Prop) (p : (Rows) → ℝ)
    (hp : ∀ T, |p T| ≤ 1) (F : (Rows) → ℝ) :
    |𝔼 T, flag (L T)*p T*F T|^M ≤ density L^(M-1) * (𝔼 T, F T^M) := by
  refine (supported hr L (fun T ↦ flag (L T)*p T*F T)
    (fun T ht ↦ by simp [flag,ht])).trans ?_
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (density_nonneg _) _)
  apply Finset.expect_le_expect
  intro T _
  have he (x : ℝ) : |x|^M = x^M := by
    rw [← Nat.succ_pred_eq_of_pos hr,pow_succ',pow_mul,pow_mul,sq_abs]
  rw [← he,← he (F T),abs_mul,abs_mul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_of_le_one_right (abs_nonneg _) (hp T)).trans (flag_bound _))) _

local notation "costAt" B:max => K^(M-1) * (B/(2:ℝ)^a)^n

theorem leaf_estimate (hr : 0 < r) (fit : Estimate M a δ C) (hG : Covers r G)
    (f : fn) (hf : ∀ x z, |f x z| ≤ 1) (hb : ∀ x, Balanced r (f x))
    (L : (Rows) → Prop) (R : Bits n → Prop)
    (p : (Rows) → ℝ) (q : Bits n → ℝ) (hp : ∀ T, |p T| ≤ 1) (hq : ∀ x, |q x| ≤ 1) :
    |rect f L R (fun T x ↦ p T * q x)|^M ≤ (costAt C) * density L^(M-1) * density R^(M-a) := by
  let g := fun x z ↦ flag (R x)*q x*f x z
  have hg (x z) : |g x z| ≤ 1 := by
    unfold g
    rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (hf x z)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (hq x)).trans (flag_bound _))
  have hbal (x) : Balanced r (g x) := by
    intro z
    unfold g
    rw [← Finset.mul_expect,hb x z,mul_zero]
  have hv := moment_bound fit hG R g hg hbal (fun x hx _ ↦ by simp [g,flag,hx])
  have he : rect f L R (fun T x ↦ p T*q x) =
      𝔼 T, flag (L T)*p T*(𝔼 x, g x (-binarySubsetSum T x)) := by
    unfold rect g
    simp only [Finset.mul_expect]
    exact Finset.expect_congr rfl fun _ _ ↦ Finset.expect_congr rfl fun _ _ ↦ by ring
  rw [he]
  refine (protect hr L p hp _).trans ?_
  convert mul_le_mul_of_nonneg_left hv (pow_nonneg (density_nonneg L) (M-1)) using 1
  ring

theorem at_leaf (hr : 0 < r) (fit : Fit M a δ) (hG : Covers r G)
    (f : fn) (hf : ∀ x z, |f x z| ≤ 1) (hb : ∀ x, Balanced r (f x))
    (L : (Rows) → Prop) (R : Bits n → Prop)
    (p : (Rows) → ℝ) (q : Bits n → ℝ) (hp : ∀ T, |p T| ≤ 1) (hq : ∀ x, |q x| ≤ 1) :
    |rect f L R (fun T x ↦ p T * q x)|^M ≤ H * density L^(M-1) * density R^(M-a) :=
  leaf_estimate hr (estimate_two fit) hG f hf hb L R p q hp hq

theorem rect_left (f : fn) (L : (Rows) → Prop) (R : Bits n → Prop) (P Q : pt)
    (t : (Rows) → Bool) :
    rect f L R (fun T x ↦ if t T then P T x else Q T x) =
    rect f (branch L t true) R P + rect f (branch L t false) R Q := by
  simp only [rect,← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun T _ ↦ Finset.expect_congr rfl fun x _ ↦ ?_
  cases ht : t T <;> simp [flag,branch,ht]

theorem rect_right (f : fn) (L : (Rows) → Prop) (R : Bits n → Prop) (P Q : pt)
    (t : Bits n → Bool) :
    rect f L R (fun T x ↦ if t x then P T x else Q T x) =
    rect f L (branch R t true) P + rect f L (branch R t false) Q := by
  simp only [rect,← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun T _ ↦ Finset.expect_congr rfl fun x _ ↦ ?_
  cases ht : t x <;> simp [flag,branch,ht]

variable {b : ℕ}

theorem tree_estimate (hr : 0 < r) (fit : Estimate M a δ C) (hG : Covers r G)
    (f : fn) (hf : ∀ x z, |f x z| ≤ 1) (hb : ∀ x, Balanced r (f x))
    (L : (Rows) → Prop) (R : Bits n → Prop) {P : pt} (h : Tree a b P) :
    |rect f L R P|^M ≤ (2:ℝ)^b * (costAt C) * density L^(M-1) * density R^(M-a) := by
  have hm : 0 < (M : ℕ) := by positivity
  have hC := fit.nonneg
  have hd : 0 ≤ (costAt C) := by positivity
  induction h generalizing L R with
  | @leaf b p q hp hq =>
    have ht : (1:ℝ) ≤ 2^b := one_le_pow₀ (by norm_num)
    have hl := density_nonneg L
    have hu := density_nonneg R
    refine (leaf_estimate hr fit hG f hf hb L R p q hp hq).trans ?_
    calc
      _ ≤ 2^b * ((costAt C) * density L^(M-1) * density R^(M-a)) :=
        le_mul_of_one_le_left (by positivity) ht
      _ = _ := by ring
  | @left b P Q t _ _ ih ig =>
    have hu := density_nonneg R
    have h₁ := ih (branch L t true) R
    have h₂ := ig (branch L t false) R
    rw [mul_right_comm _ _ (density R^(M-a))] at h₁ h₂
    rw [rect_left]
    refine (children hm (show 1 ≤ M from hm) (by positivity)
      (density_nonneg _) (density_nonneg _) h₁ h₂).trans ?_
    rw [halves,pow_succ]
    exact le_of_eq (by ring)
  | @right b P Q t _ _ ih ig =>
    have hl := density_nonneg L
    rw [rect_right]
    refine (children hm fit.toFit.le (by positivity) (density_nonneg _) (density_nonneg _)
      (ih L (branch R t true)) (ig L (branch R t false))).trans ?_
    rw [halves,pow_add]
    exact le_of_eq (by ring)

theorem tree_bound (hr : 0 < r) (fit : Fit M a δ) (hG : Covers r G)
    (f : fn) (hf : ∀ x z, |f x z| ≤ 1) (hb : ∀ x, Balanced r (f x))
    (L : (Rows) → Prop) (R : Bits n → Prop) {P : pt} (h : Tree a b P) :
    |rect f L R P|^M ≤ (2:ℝ)^b * H * density L^(M-1) * density R^(M-a) :=
  tree_estimate hr (estimate_two fit) hG f hf hb L R h

theorem adaptive_estimate (hr : 0 < r) (fit : Estimate M a δ C) (hG : Covers r G)
    (f : fn) (hf : ∀ x z, |f x z| ≤ 1) (hb : ∀ x, Balanced r (f x))
    {P : pt} (h : Tree a b P) :
    |𝔼 T, 𝔼 x, f x (-binarySubsetSum T x) * P T x|^M ≤ (2:ℝ)^b * (costAt C) := by
  have hv := tree_estimate hr fit hG f hf hb (fun _ ↦ True) (fun _ ↦ True) h
  simpa [rect,density,flag] using hv

theorem adaptive (hr : 0 < r) (fit : Fit M a δ) (hG : Covers r G)
    (f : fn) (hf : ∀ x z, |f x z| ≤ 1) (hb : ∀ x, Balanced r (f x))
    {P : pt} (h : Tree a b P) :
    |𝔼 T, 𝔼 x, f x (-binarySubsetSum T x) * P T x|^M ≤ (2:ℝ)^b * H :=
  adaptive_estimate hr (estimate_two fit) hG f hf hb h

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeSparse
