import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectangleUpper

/-! # Linear exclusion at both ends of the split-count range -/

open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired.Energy.Top
open Prediction Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Tangent.Clique

def cutoffAt (k : ℕ) := Nat.sqrt (scale k ^ 2 / 2)

theorem upper_room (k : ℕ) :
    (sourceDimension k + sourceDimension k) * cutoffAt k ^ 2 ≤ half k := by
  have h : 2 * cutoffAt k ^ 2 ≤ scale k ^ 2 := by
    have hs := Nat.sqrt_le' (scale k ^ 2 / 2)
    unfold cutoffAt
    omega
  rw [← mul_two,mul_assoc]
  exact Nat.mul_le_mul_left _ h

theorem linear (k : ℕ) : scale k / 2 ≤ cutoffAt k ∧ cutoffAt k ≤ scale k := by
  have hs := Nat.sqrt_le' (scale k ^ 2 / 2)
  unfold cutoffAt
  constructor
  · rw [Nat.le_sqrt, ← pow_two]
    have hh : 2 * (scale k / 2) ≤ scale k := by omega
    have hm := Nat.pow_le_pow_left hh 2
    rw [mul_pow] at hm
    omega
  · nlinarith [Nat.div_le_self (scale k ^ 2) 2]

variable (D : ∀ k, ViewObserver k)

def trial (k : ℕ) :=
  experiment (matching k) (room k) (Interaction.fits k) (native k) (publicSamples k) (D k)
    (Nat.sqrt (scale k)) (scale k) (cutoffAt k)

noncomputable def remainder (k : ℕ) :=
  -((-1:ℝ)^(cutoffAt k + scale k) * rest (matching k) (fresh k) (room k)
    (native k) (publicSamples k) (D k) (Nat.sqrt (scale k)) (scale k) (cutoffAt k))

theorem circular_iff
    (hc : negligible (fun k ↦ ENNReal.ofReal (Prefix.narrowCost (trial D) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remainder D k|) := by
  have hw := Restriction.wide_negligible (r := sourceDimension) (trial D) hc
  simp_rw [← Direct.origin]
  apply Internal.Shuffle.transfer
  let Y : Polynomial ℕ := 2 * (2 * (Polynomial.X + 1) + 1)
  let P := 4 * Y^2 * Y * Y
  refine negligible_of_le ?_ (negligible_polynomial_mul hw P)
  intro k
  have hp : P.eval k = 4 * (Sides.factor (scale k))^2 * Sides.factor (scale k) *
      Sides.factor (scale k) := by simp [P,Y,Sides.factor,scale]
  have hs : Nat.sqrt (scale k) ≤ scale k := by nlinarith [Nat.sqrt_le' (scale k)]
  have he : Sides.factor (Nat.sqrt (scale k)) ≤ Sides.factor (scale k) := by
    unfold Sides.factor
    omega
  have hu : Sides.factor (cutoffAt k) ≤ Sides.factor (scale k) := by
    have := (linear k).2
    unfold Sides.factor
    omega
  rw [remainder,comparison (matching k) (fresh k) (room k) (Interaction.fits k) _ _ _ _ _ _
    (Nat.sqrt_le' _) (Nat.sqrt_pos.mpr (scale_pos k)) le_rfl (upper_room k),hp,
    ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  gcongr

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired.Energy.Top
