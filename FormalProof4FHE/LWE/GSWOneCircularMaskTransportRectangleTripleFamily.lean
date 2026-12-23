import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectangleTriple

/-! # A linear disagreement cutoff and two group cutoffs at the reusable native parameters -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Shared
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Tangent.Clique

variable (D : ∀ k, ViewObserver k)

def trial (k : ℕ) :=
  test (fits_cells k) (Extrapolate.fits k) (native k) (publicSamples k) (D k)
    (Nat.sqrt (scale k)) (scale k)

noncomputable def remainder (k : ℕ) :=
  -((-1:ℝ)^scale k * surviving (fits_cells k) (native k) (publicSamples k) (fresh k) (D k)
    (Nat.sqrt (scale k)) (scale k))

theorem circular_iff
    (hc : negligible (fun k ↦ ENNReal.ofReal (Prefix.narrowCost (trial D) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remainder D k|) := by
  have hw := Restriction.wide_negligible (r := Extrapolate.dim) (trial D) hc
  simp_rw [← Direct.origin]
  apply Internal.Shuffle.transfer
  let P : Polynomial ℕ := 2 * (2 * (2 * (Polynomial.X + 1) + 1))^2 * (2 * (2 * (Polynomial.X + 1) + 1))
  refine negligible_of_le ?_ (negligible_polynomial_mul hw P)
  intro k
  have hp : P.eval k = 2 * (Sides.factor (scale k))^2 * Sides.factor (scale k) := by simp [P, Sides.factor, scale]
  have hs : Nat.sqrt (scale k) ≤ scale k := by
    have h := Nat.sqrt_le' (scale k)
    nlinarith
  have he : Sides.factor (Nat.sqrt (scale k)) ≤ Sides.factor (scale k) := by
    unfold Sides.factor
    omega
  rw [remainder, bound (fits_cells k) (Extrapolate.fits k) _ _ _ _ _ _
    (Nat.sqrt_le' _) (Nat.sqrt_pos.mpr (scale_pos k)) (Extrapolate.cover k).le,hp, ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  exact_mod_cast Nat.mul_le_mul_right (Sides.factor (scale k))
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left he 2))

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Shared
