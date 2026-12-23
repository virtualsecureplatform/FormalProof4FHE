import FormalProof4FHE.LWE.GSWOneCircularMaskTransportMixPass
import FormalProof4FHE.LWE.GSWOneCircularTriangleLoss

/-! # Public-row feasibility at the original dimension and sample count -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Mix
open Restriction Prediction GSWSelfKey GSWSampling Layer Security
  RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {r : ℕ → ℕ} (E : ∀ k, Block.Pool.LayoutAt (r k) (dimension k))

noncomputable def unavailable (k : ℕ) :=
  Pr[empty (native k) (publicSamples k) (E k) (weight k) |
    ($ᵗ Table (modulus k) (r k) (publicSamples k))].toReal

theorem margin (k d : ℕ) (hd : d ≤ dimension k) :
    modulus k ^ d * 2 ^ (2*k) ≤ 2 ^ (growth k + 2*k) := by
  unfold modulus growth
  rw [← pow_mul, ← pow_add, Nat.mul_comm (scale k ^ 2)]
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (by omega)) _)

theorem unavailable_le (k : ℕ) :
    unavailable E k ≤ (dimension k * count k : ℕ) * (1/2 : ℝ)^k := by
  have hd := dimension_le (E k)
  have h := Triangle.hash_bound_of_margin k _ _ (margin k (r k) hd)
  refine (empty_le (native k) (E k) (growth k + 2*k) (weight k)).trans ?_
  have ha := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (r k) (α := ℝ))
  unfold Recycle.cost at ha ⊢
  rw [Nat.cast_mul, mul_comm (↑(errorCount _ _ _) : ℝ), mul_assoc]
  refine ha.trans ?_
  rw [Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity)

theorem unavailable_negligible :
    negligible (fun k ↦ ENNReal.ofReal (unavailable E k)) := by
  refine negligible_of_le ?_ (negligible_polynomial_mul DiscreteGaussianTail.half_pow_negligible
    (dimPoly * rowPolynomial))
  intro k
  rw [Polynomial.eval_mul, dim_eval, rowPolynomial_eval, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (unavailable_le E k)

variable (C : ∀ k, Solver (modulus k) (r k) (publicSamples k) (count k))

def plan (k : ℕ) := Fit.publicPlans (native k) (publicSamples k) (E k)
  (update (source (native k) (publicSamples k)) (C k))
  (public_rows (native k) (publicSamples k) (C k))

noncomputable def missed (k : ℕ) :=
  Pr[gap (native k) (publicSamples k) (E k) (C k) (weight k) |
    ($ᵗ Table (modulus k) (r k) (publicSamples k))].toReal

theorem risk_negligible (hm : negligible (fun k ↦ ENNReal.ofReal (missed E C k))) :
    negligible (fun k ↦ ENNReal.ofReal (Fit.innerRisk (native k) (publicSamples k) (E k)
      (update (source (native k) (publicSamples k)) (C k)) (weight k))) := by
  refine negligible_of_le ?_ (negligible_ofReal_add (unavailable_negligible E) hm)
  exact fun k ↦ ENNReal.ofReal_le_ofReal (risk _ _ _ (C k) _)

theorem circular (D : ∀ k, ViewObserver k)
    (hc : negligible (fun k ↦ ENNReal.ofReal (Flood.cost D E (plan E C) k)))
    (hm : negligible (fun k ↦ ENNReal.ofReal (missed E C k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  refine Fit.circular_of_inner D E
    (fun k ↦ update (source (native k) (publicSamples k)) (C k))
    (fun k ↦ public_rows _ _ (C k)) (fun k ↦ degree _ (C k))
    (fun k ↦ narrowPrecision k + r k * (publicSamples k * narrowPrecision k))
    (dimPoly * rowPolynomial) ?_ (fun k ↦ small _ (C k) _) hc (risk_negligible E C hm)
  intro k
  rw [Polynomial.eval_mul, dim_eval, rowPolynomial_eval, add_mul, one_mul, add_comm,
    mul_assoc]
  have hp : publicSamples k ≤ errorCount (native k) (dimension k) (publicSamples k) :=
    Nat.le_add_right _ _
  have hd := dimension_le (E k)
  gcongr <;> omega

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Mix
