import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectangleParseval

/-! # A negligible second moment for the weighted split-set sums -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired.Energy
open Interaction GSWSampling Prediction Extrapolate Tangent Tangent.Clique Sides
  Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable (D : ∀ k, ViewObserver k)

def check (k : ℕ) := pooled (matching k) (room k) (native k) (publicSamples k) (D k)
  (Nat.sqrt (scale k))

noncomputable def cost (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (half k) (Security.count k + Security.count k) (narrow k))
    (NoiseFlooding.reduction (fresh k) (check D k))

noncomputable def aggregate (k : ℕ) :=
  bucket (matching k) (fresh k) (room k) (native k) (publicSamples k) (D k)
    (Nat.sqrt (scale k))

noncomputable def contribution (k : ℕ) (x : Bits (half k)) := aggregate D k x *
  Sides.multiplier (sourceDimension k) (scale k) (support x)

theorem total_eq (k : ℕ) : Paired.remainder D k =
    -((-1:ℝ)^scale k * ∑ x, contribution D k x) := by
  rw [Paired.remainder,regroup (matching k) _ (room k) _ _ _ _ (Nat.sqrt_le' _) _ le_rfl]
  rfl

theorem below (k : ℕ) (x : Bits (half k)) (h : (support x).card < scale k) :
    contribution D k x = 0 := by
  rw [contribution,multiplier_zero _ _ (show sourceDimension k * scale k ^ 2 ≤ half k from le_rfl)
    _ h,mul_zero]

noncomputable def second (k : ℕ) := ∑ x, (contribution D k x)^2

theorem decay (hc : negligible (fun k ↦ ENNReal.ofReal (cost D k))) :
    negligible (fun k ↦ ENNReal.ofReal (second D k)) := by
  have hw := Menu.double_wide (r := half) (check D) hc
  let X : Polynomial ℕ := 2 * (Polynomial.X + 1) + 1
  let P := X^2 * (16 * (2*X)^4)
  refine negligible_of_le ?_ (negligible_polynomial_mul hw P)
  intro k
  let r := Nat.sqrt (scale k)
  have hs : r ≤ scale k := by nlinarith [show r^2 ≤ scale k from Nat.sqrt_le' _]
  have hp : P.eval k = (2*scale k+1)^2 * (16 * (Sides.factor (scale k))^4) := by
    simp [P,X,scale,Sides.factor]
  have hb := bound (matching k) (fresh k) (room k) (native k) (publicSamples k) (D k)
    r (Nat.sqrt_le' _)
  have hsum : second D k ≤ ((2*scale k+1:ℕ):ℝ)^2 * (∑ x, (aggregate D k x)^2) := by
    rw [second,Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [contribution,mul_pow,mul_comm, kernel_eq _ _
      (show sourceDimension k * scale k ^ 2 ≤ half k from le_rfl)]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((kernel_bound _ _ (scale_pos k) _).trans
      (le_abs_self _))) (sq_nonneg _)
  rw [hp,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine hsum.trans ?_
  push_cast
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ (advantage_nonneg _ _))
  have hle : Sides.factor r ≤ Sides.factor (scale k) := by unfold Sides.factor; omega
  gcongr

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired.Energy
