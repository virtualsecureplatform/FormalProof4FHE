import FormalProof4FHE.LWE.GSWOneCircularTensorPass

/-! # Simultaneous certificate existence at reusable interval parameters -/

open OracleComp
open scoped FormalProof4FHE ENNReal Classical

namespace FormalProof4FHE.LWE.GSWOneCircular.Tensor
open Recycle IntervalCover RecursiveQuadraticParameters GSWQuadraticPreimageParameters

def width (k : ℕ) := 3 * (scale k ^ 2 * dimension k) + 2 * k

noncomputable def widthPoly : Polynomial ℕ :=
  3 * ((Polynomial.X + 1)^2 * (2 * (Polynomial.X + 1)^5)) + 2 * Polynomial.X

theorem dim_eq (k : ℕ) : dimension k = 2 * scale k ^ 5 := by
  simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
    RecursiveFeaturePublicKeyParameters.dimension, binaryDimension]

theorem width_eval (k : ℕ) : widthPoly.eval k = width k := by
  simp [widthPoly, width, binaryDimension, scale]

theorem budget_ok : ∀ᶠ k in Filter.atTop,
    width k * width k * (narrowPrecision k * narrowPrecision k) + 1 + dimension k ≤
      precision k := by
  let t : Polynomial ℕ := Polynomial.X + 1
  filter_upwards [eventually_ready, eventually_polynomial_lt
    (widthPoly * widthPoly * (t^4 * t^4) + 1 + 2*t^5)] with k hk hp
  have h : k ≤ scale k ^ 2 - 4 * bits k := by
    have hb := hk.2
    unfold scale at *
    nlinarith [Nat.sub_add_cancel (show 4 * bits k ≤ (k+1)^2 by nlinarith)]
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  simpa only [t, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, width_eval,
    narrowPrecision, dim_eq, scale] using hp.le

theorem scaled_loss (a k : ℕ) :
    (2:ℝ)^a * Real.sqrt (2^a / 2^(3*a + 2*k)) ≤ (2^k)⁻¹ := by
  rw [show 3*a + 2*k = a + (a+k)*2 by omega, pow_add, pow_mul, pow_add]
  rw [← div_div,
    div_self (by positivity), Real.sqrt_div (by norm_num), Real.sqrt_one,
    Real.sqrt_sq (by positivity)]
  exact le_of_eq (by field_simp)

abbrev Columns (k : ℕ) := Recycle.Table (Vec (modulus k) (dimension k)) (width k)

def missing (k : ℕ) (A : Columns k) : Prop :=
  ¬ ∀ (u v : Fin (dimension k)) (W : ℕ), ∃ C : Fraction.Certificate (dimension k) (width k),
    Fraction.Pass (rows A,0) C u v W (narrowPrecision k) (precision k)

theorem simultaneous : ∀ᶠ k in Filter.atTop,
    Pr[missing k | $ᵗ Columns k].toReal ≤ ((2:ℝ)^k)⁻¹ := by
  filter_upwards [budget_ok] with k hk
  refine (failure_bound (missing k) (fun A ha hn ↦
    hn fun u v W ↦ exists_pass A ha u v W _ _ hk)).trans ?_
  simp only [Vec, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow,
    width, modulus, Nat.cast_ofNat, ← pow_mul]
  exact scaled_loss _ _

end FormalProof4FHE.LWE.GSWOneCircular.Tensor
