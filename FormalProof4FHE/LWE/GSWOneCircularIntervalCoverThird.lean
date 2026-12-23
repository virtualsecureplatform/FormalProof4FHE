import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverSampler
import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverPivot

/-! # Shortening a public tensor by repeated division by three -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Accept.Third
open Tensor.Frame Fraction Recycle
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit

variable {q n r w : ℕ} [NeZero q]
abbrev Digits (q r : ℕ) := Fraction.Index r → ZMod q
abbrev Bank (r : ℕ) := Fraction.Index r → Fraction.Index r → ℕ
variable (A : Matrix (Fin n) (Fin r) (ZMod q)) (H : Bank r)
local notation "I" => Fraction.Index r

def phi (x : Digits q r) (i j : Fin n) :=
  ∑ a, x a * (A i a.1 * A j a.2)

structure Valid (b : ℕ) : Prop where
  small : ∀ a t, H a t ≤ b
  third : ∀ a i j, 3 * phi A (fun t ↦ H a t) i j = A i a.1 * A j a.2

def step (x : Digits q r) : Digits q r := fun t ↦
  ((x t).val / 3 + ∑ a, (x a).val % 3 * H a t : ℕ)

theorem step_eq {b : ℕ} (h : Valid A H b) (x : Digits q r) (i j : Fin n) :
    3 * phi A (step H x) i j = phi A x i j := by
  simp only [phi, step, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, add_mul,
    Finset.sum_mul, Finset.sum_add_distrib, mul_add]
  rw [Finset.sum_comm (s := Finset.univ (α := I)) (t := Finset.univ (α := I))]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have he := h.third a i j
  unfold phi at he
  have hx : (x a) = (↑((x a).val % 3) : ZMod q) + 3 * ↑((x a).val / 3) := by
    simpa using (congrArg (fun z : ℕ ↦ (z : ZMod q)) (Nat.mod_add_div (x a).val 3)).symm
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [mul_left_comm (3:ZMod q) (↑((x a).val % 3)) _, he]
  conv_rhs => rw [hx]
  ring

def run (x : Digits q r) : ℕ → Digits q r
  | 0 => x
  | l+1 => step H (run x l)

theorem invariant {b : ℕ} (h : Valid A H b) (x : Digits q r) (l : ℕ) (i j : Fin n) :
    3^l * phi A (run H x l) i j = phi A x i j := by
  induction l with
  | zero => simp [run]
  | succ l ih => rw [run, pow_succ, mul_assoc, step_eq A H h, ih]

theorem bound {b : ℕ} (h : ∀ a t, H a t ≤ b) (x : Digits q r) (l : ℕ) (t : I) :
    (run H x l t).val ≤ q / 2^l + 3 * (r*r) * b := by
  induction l with
  | zero => simp only [run, pow_zero, Nat.div_one]; exact (ZMod.val_lt _).le.trans (by omega)
  | succ l ih =>
    rw [run, step, ZMod.val_natCast, pow_succ, ← Nat.div_div_eq_div_mul]
    refine (Nat.mod_le _ _).trans ?_
    have hu : (∑ a, (run H x l a).val % 3 * H a t) ≤ r*r*(2*b) := by
      simpa [Fraction.Index] using Finset.sum_le_sum (s := Finset.univ) (fun a _ ↦
        Nat.mul_le_mul (show (run H x l a).val % 3 ≤ 2 by omega) (h a t))
    rw [show r*r*(2*b) = 2*(r*r*b) by ring] at hu
    rw [mul_assoc 3] at ih ⊢
    generalize q / 2^l = z at ih ⊢
    omega

omit [NeZero q] in
theorem unit (hq : q = 2^w) : IsUnit (3 : ZMod q) := by
  simpa using (ZMod.isUnit_iff_coprime 3 q).mpr
    (hq ▸ (show Nat.Coprime 3 2 by decide).pow_right w)

variable (u v : Fin n) (W : ℕ)

def initial (l : ℕ) : Digits q r := fun t ↦
  3^l * (Pivot.start A u v W t : ZMod q)

def output (l : ℕ) := run H (initial A u v W l) l

theorem target (hq : q = 2^w) (hi : A * Pivot.compute A n = 1)
    {b : ℕ} (h : Valid A H b) (i j : Fin n) :
    phi A (output A H u v W w) i j = if i = u ∧ j = v then (W : ZMod q) else 0 := by
  apply ((unit hq).pow w).mul_right_inj.mp
  rw [output, invariant A H h, ← Pivot.target A hi u v W i j]
  simp only [phi, initial, mul_assoc, ← Finset.mul_sum, imageAt]
  rfl

theorem score_le (hq : q = 2^w) (hi : A * Pivot.compute A n = 1)
    {b : ℕ} (h : Valid A H b) (E : ℕ) :
    score A (output A H u v W w) u v W E ≤
      r*r*(1 + 3*(r*r)*b)*(E*E) + (1+n) := by
  let D := output A H u v W w
  have he (i j : Fin n) : Gates.Correction.discrepancy (rows.symm A) (model D) u v W i j = 0 := by
    rw [Gates.Correction.discrepancy, sub_eq_zero, ← target A H u v W hq hi h]
    simp only [imageAt, reduced, ZMod.coe_valMinAbs]
    rfl
  change score A D u v W E ≤ _
  simp only [score, he, ZMod.val_zero, Finset.sum_const_zero, add_zero]
  refine Nat.add_le_add_right (Nat.mul_le_mul_right _ ?_) _
  have ht (t : I) : (D t).valMinAbs.natAbs ≤ 1 + 3*(r*r)*b := by
    rw [ZMod.valMinAbs_natAbs_eq_min]
    apply (min_le_left _ _).trans
    have hb := bound H h.small (initial A u v W w) w t
    rwa [← hq, Nat.div_self (NeZero.pos q)] at hb
  simpa [Fraction.Index] using Finset.sum_le_sum (s := Finset.univ) (fun t _ ↦ ht t)

omit [NeZero q] in
theorem available (hq : q = 2^w)
    (ha : Function.Surjective (LeftoverHash.binarySubsetSum (rows.symm A))) :
    ∃ B, Valid A B 1 := by
  choose x hx using fun a : Fin r ↦ ha (fun i ↦ (3 : ZMod q)⁻¹ * A i a)
  let B : Bank r := fun a t ↦ if t.2 = a.2 ∧ x a.1 t.1 then 1 else 0
  refine ⟨B, fun a t ↦ by unfold B; split <;> decide, ?_⟩
  intro a i j
  have hs : phi A (fun t ↦ B a t) i j =
      LeftoverHash.binarySubsetSum (rows.symm A) (x a.1) i * A j a.2 := by
    simp only [phi, Fraction.Index, Fintype.sum_prod_type, LeftoverHash.binarySubsetSum,
      Finset.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    cases h : x a.1 l <;> simp [B,h]
    rfl
  rw [hs, hx]
  dsimp
  rw [← mul_assoc, ← mul_assoc, ZMod.mul_inv_of_unit _ (unit hq), one_mul]

local notation "R" => Tensor.width
open Tensor (widthPoly width_eval dim_eq)
open scoped Classical

theorem fits_eventually (B : Polynomial ℕ) :
    ∀ᶠ k in Filter.atTop,
      R k * R k * (1 + 3*(R k * R k)*B.eval k) * (narrowPrecision k * narrowPrecision k)
        + (1 + dimension k) ≤ precision k := by
  let t : Polynomial ℕ := Polynomial.X + 1
  let m := widthPoly * widthPoly
  filter_upwards [eventually_ready, eventually_polynomial_lt
    (m * (1 + 3*m*B) * (t^4*t^4) + (1 + 2*t^5))] with k hk hp
  have h : k ≤ scale k ^ 2 - 4 * IntervalCover.bits k := by
    have hb := hk.2
    unfold scale at *
    nlinarith [Nat.sub_add_cancel (show 4 * IntervalCover.bits k ≤ (k+1)^2 by nlinarith)]
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  simpa only [m,t, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, width_eval,
    narrowPrecision, dim_eq, scale] using hp.le

def ready (k : ℕ) (M : Sampler.Mask k) :=
  M * Pivot.compute M (dimension k) = 1 ∧ ∃ B, Valid M B 1

theorem abundance (k : ℕ) :
    Pr[fun X ↦ ¬ready k (rows X) | $ᵗ Tensor.Columns k].toReal ≤ ((2:ℝ)^k)⁻¹ := by
  refine (Tensor.failure_bound (fun X : Tensor.Columns k ↦ ¬ready k (rows X))
    (fun X h hn ↦ hn ?_)).trans ?_
  · have hq : modulus k = 2^(scale k ^ 2) := by unfold modulus; rfl
    have hp : 0 < scale k ^ 2 := by unfold scale; positivity
    exact ⟨Pivot.right_inverse _ hq hp (by simpa using h), available _ hq (by simpa using h)⟩
  · simp only [Vec, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow,
      Tensor.width, modulus, Nat.cast_ofNat, ← pow_mul]
    exact Tensor.scaled_loss _ _

abbrev Search := ∀ k, Sampler.Mask k → Bank (R k)
variable (F : Search)

def coefficients : Coefficients := fun k M ↦
  output M (F k M) (first k) (second k) (2^levelAt k) (scale k ^ 2)

def hit (B : Polynomial ℕ) (k : ℕ) (M : Sampler.Mask k) : Prop :=
  M * Pivot.compute M (dimension k) = 1 ∧ Valid M (F k M) (B.eval k)

noncomputable def rate (B : Polynomial ℕ) (k : ℕ) :=
  Pr[hit F B k | $ᵗ Sampler.Mask k].toReal

theorem circular (B P : Polynomial ℕ) (O : ∀ k, ViewObserver k) {C : Polynomial ℕ}
    (hl : HardAt (fun k ↦ trials P k * R k)) (hd : Small O C)
    (hs : SmallDigits (coefficients F))
    (hp : ∀ᶠ k in Filter.atTop, 1 ≤ ((P.eval k : ℕ) : ℝ) * rate F B k) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (O k))) := by
  refine circular_of_coefficients (coefficients F) P O hl hd ?_ hs
  filter_upwards [hp, fits_eventually B] with k hk hb
  refine hk.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold rate passRate
  apply ENNReal.toReal_mono probEvent_ne_top
  apply probEvent_mono
  intro M _ hM
  apply (Sampler.valid _ _ _).mpr
  exact (score_le M (F k M) (first k) (second k) (2^levelAt k)
    (show modulus k = 2^(scale k ^ 2) by unfold modulus; rfl) hM.1 hM.2 _).trans hb

end FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Accept.Third
