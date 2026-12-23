import FormalProof4FHE.LWE.GSWOneCircularHintGramDivisor
import FormalProof4FHE.LWE.GSWOneCircularMixedApprox

/-! # Polynomial auxiliary modulus and simultaneous availability of quadratic approximations -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Gram.Moment.Divisor
open IntervalCover GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Mixed.Normal (base factor_lower)
open Recycle

def extra (k : ℕ) := Nat.clog 2 (2 * base k)
def allowance (k : ℕ) := 2 ^ extra k
def exponent (k : ℕ) := 4 * bits k + extra k
def small (k : ℕ) := 2 ^ exponent k
def samples (k : ℕ) := exponent k * dimension k + 2*k
def multiplier (k : ℕ) := 2 ^ (scale k ^ 2 - exponent k)
def target (k : ℕ) := 2 ^ (2 * bits k + extra k)

instance (k : ℕ) : NeZero (small k) := ⟨by unfold small; positivity⟩

theorem allowance_bounds (k : ℕ) : 2 * base k ≤ allowance k ∧ allowance k ≤ 4 * base k := by
  have hp : 0 < extra k := Nat.clog_pos (by decide) (by unfold base; omega)
  refine ⟨Nat.le_pow_clog (by decide : 1 < 2) _,?_⟩
  have ht : 2 ^ (extra k).pred < 2 * base k := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by unfold base; omega : 1 < 2 * base k)
  unfold allowance
  rw [← Nat.succ_pred_eq_of_pos hp,pow_succ]
  omega

noncomputable def auxPoly : Polynomial ℕ :=
  let t : Polynomial ℕ := Polynomial.X + 1
  (2 * poly)^4 * (4 * (Tensor.widthPoly * Tensor.widthPoly * (t^4 * t^4) + 1 + 2*t^5))

theorem polynomial (k : ℕ) : small k ≤ auxPoly.eval k := by
  have h : small k = factorBits k ^ 4 * allowance k := by
    unfold small exponent allowance factorBits
    rw [pow_add,Nat.mul_comm 4, pow_mul]
  rw [h]
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left (factor_bounds k).2 4)
    (allowance_bounds k).2).trans_eq ?_
  simp only [auxPoly,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_one,Tensor.width_eval,
    base,narrowPrecision,Tensor.dim_eq,scale]

theorem eventually_fits : ∀ᶠ k in Filter.atTop, exponent k ≤ scale k ^ 2 := by
  filter_upwards [eventually_polynomial_lt auxPoly] with k hk
  have hl : 2 ^ exponent k < 2 ^ k := (polynomial k).trans_lt hk
  have he : exponent k < k := lt_of_not_ge fun hh ↦ hl.not_ge (Nat.pow_le_pow_right (by decide) hh)
  unfold scale
  nlinarith

variable {k : ℕ} (hk : exponent k ≤ scale k ^ 2)
include hk

theorem modulus_eq : multiplier k * small k = modulus k := by
  unfold multiplier small modulus
  rw [← pow_add,Nat.sub_add_cancel hk]

theorem precision_eq : multiplier k * allowance k = precision k := by
  unfold multiplier allowance precision
  rw [← pow_add]
  unfold exponent at *
  exact congrArg (fun z : ℕ ↦ 2^z) (by omega)

theorem target_eq : multiplier k * target k = 2^levelAt k := by
  unfold multiplier target levelAt
  rw [← pow_add]
  unfold exponent at *
  exact congrArg (fun z : ℕ ↦ 2^z) (by omega)

theorem width_le : samples k ≤ Tensor.width k := by
  have := Nat.mul_le_mul_right (dimension k) hk
  unfold samples Tensor.width
  omega

theorem budget :
    samples k * samples k * (narrowPrecision k * narrowPrecision k) +
      (1 + dimension k) ≤ allowance k := by
  refine le_trans (b := base k) ?_ (by have := (allowance_bounds k).1; omega)
  unfold base
  rw [Nat.add_assoc]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul (width_le hk) (width_le hk))) _

omit hk

abbrev Input (k : ℕ) := Masks (small k) (dimension k) (samples k)
abbrev Columns (k : ℕ) := Recycle.Table (Vec (small k) (dimension k)) (samples k)

def missing (k : ℕ) (A : Input k) :=
  ¬ ∀ (u v : Fin (dimension k)) (w : ℕ), ∃ H,
    hit A H u v w (narrowPrecision k) (allowance k)

theorem available {d n r E T b : ℕ} [NeZero d] (hd : d = 2^b)
    (hr : r = b*n + 2*k) (ht : r*r*(E*E) + (1+n) ≤ T) :
    Pr[fun A ↦ ¬ ∀ (u v : Fin n) (w : ℕ), ∃ H, hit A H u v w E T |
      $ᵗ Masks d n r].toReal ≤ ((2:ℝ)^k)⁻¹ := by
  classical
  let P := fun A : Masks d n r ↦ ¬ ∀ (u v : Fin n) (w : ℕ), ∃ H, hit A H u v w E T
  have hh := evalDist_map_bijective_uniform_cross (α := Recycle.Table (Vec d n) r)
    (β := Masks d n r) rows rows.bijective
  rw [← probEvent_congr' (p := P) (q := P) (fun _ _ ↦ Iff.rfl) hh,probEvent_map]
  refine (Tensor.Difference.failure (fun A : Recycle.Table (Vec d n) r ↦ P (rows A))
    (fun A ha hn ↦ hn fun u v w ↦ exists_hit u v w A ha _ _ ht)).trans ?_
  simp only [Vec,Fintype.card_fun,Fintype.card_fin,ZMod.card,hd,Nat.cast_pow,
    Nat.cast_ofNat,← pow_mul,hr]
  rw [pow_add, ← div_div, div_self (by positivity), Real.sqrt_div (by norm_num), Real.sqrt_one]
  rw [Nat.mul_comm 2 k, pow_mul,Real.sqrt_sq (by positivity)]
  exact le_of_eq (one_div _)

theorem simultaneous : ∀ᶠ k in Filter.atTop,
    Pr[missing k | $ᵗ Input k].toReal ≤ ((2:ℝ)^k)⁻¹ := by
  filter_upwards [eventually_fits] with k hk
  exact available (d := small k) (b := exponent k) rfl rfl (budget hk)

attribute [local irreducible] small samples multiplier target allowance

abbrev Propose (k : ℕ) := Input k → Coeff (samples k)

variable (F : ∀ k, Propose k)

def solves (k : ℕ) (A : Input k) :=
  hit A (F k A) (first k) (second k) (target k) (narrowPrecision k) (allowance k)

def compile {d q n r : ℕ} [NeZero q]
    (G : Masks d n r → Coeff r) (a : ℕ) (u v : Fin n) (w E T : ℕ) (A : Masks q n r) :=
  let Y : Masks d n r := A.map (fun x ↦ (x.val : ZMod d))
  let U := inflate n a (G Y)
  (Balance.balanced (A,0) U u v w, Balance.room U q E T)

set_option maxHeartbeats 600000 in
def build (k : ℕ) : Search k (samples k) :=
  compile (q := modulus k) (F k) (multiplier k) (first k) (second k) (2^levelAt k)
    (narrowPrecision k) (precision k)

theorem transfer (hk : exponent k ≤ scale k ^ 2) (h : small k ∣ modulus k)
    (A : Fraction.Masks k (samples k))
    (hp : solves F k (reduce h _ _ A)) :
    passesAt (r := samples) (build F) k A := by
  let Y : Input k := A.map (fun x ↦ (x.val : ZMod (small k)))
  have he : reduce h _ _ A = Y := by
    ext i j
    change ZMod.castHom h (ZMod (small k)) (A i j) = ((A i j).val : ZMod (small k))
    rw [← map_natCast (ZMod.castHom h (ZMod (small k))),ZMod.natCast_zmod_val]
  have ht := lift_hit A (F k (reduce h _ _ A)) (first k) (second k) (target k) h
    (modulus_eq hk) (narrowPrecision k) (allowance k) hp
  rw [target_eq hk, precision_eq hk, he] at ht
  exact Balance.complete _ _ _ _ _ _ _ ht

theorem rate (hk : exponent k ≤ scale k ^ 2) :
    Pr[solves F k | $ᵗ Input k].toReal ≤ rateAt (r := samples) (build F) k := by
  have h : small k ∣ modulus k := ⟨multiplier k, by rw [mul_comm,modulus_eq hk]⟩
  rw [← uniform h (solves F k)]
  apply ENNReal.toReal_mono probEvent_ne_top
  exact probEvent_mono fun A _ ↦ transfer F hk h A

theorem circular (P : Polynomial ℕ) (D : ∀ k, ViewObserver k)
    (hp : ∀ᶠ k in Filter.atTop,
      1 ≤ ((P.eval k:ℕ):ℝ) * Pr[solves F k | $ᵗ Input k].toReal)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal (binaryGap
      (IntervalCover.plan (r := fun a ↦ trials P a * samples a)
        (solver (r := samples) (build F) P)) (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) := by
  refine Moment.circular (r := samples) (build F) P D ?_ hz hc
  filter_upwards [hp,eventually_fits] with k h hk
  exact h.trans (mul_le_mul_of_nonneg_left (rate F hk) (Nat.cast_nonneg _))

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Gram.Moment.Divisor
