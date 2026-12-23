import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectangleClasses

/-! # A uniform estimate on polynomially many signed frequency classes suffices -/

open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired
open Prediction Interaction Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem class_count (m l r t : ℕ) :
    (classes m l r t).card ≤ (m+1)*((m+1)*(l+1)) := by
  simp only [classes, Finset.card_product,Nat.card_Icc]
  gcongr <;> omega

def indices (k : ℕ) := classes (scale k) (half k) (Nat.sqrt (scale k)) (scale k)

variable (D : ∀ k, ViewObserver k)

noncomputable def total (k : ℕ) :=
  balance (matching k) (room k) (native k) (publicSamples k) (fresh k) (D k)

theorem estimate (k : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (ht : ∀ c ∈ indices k, |total D k c| ≤ b) :
    |remainder D k| ≤
      ((((scale k+1)*((scale k+1)*(half k+1)) * ((2*scale k+1)^3) : ℕ) : ℝ)) * b := by
  let m := scale k
  let r := Nat.sqrt m
  have hr : 0 < r := Nat.sqrt_pos.mpr (scale_pos k)
  have hm : 0 < m := scale_pos k
  have hs : r ≤ m := by nlinarith [show r^2 ≤ m from Nat.sqrt_le' _]
  rw [remainder, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow,one_mul,
    grouped (matching k) (room k) _ _ _ _ _ (scale k) (Nat.sqrt_le' _) le_rfl]
  let L := ((2*m+1 : ℕ) : ℝ)
  have hu (j : ℕ) : |Sides.kernel 1 r m j| ≤ L :=
    (Sides.kernel_bound 1 r hr _).trans (by unfold L; gcongr)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _ ∈ indices k, b * L * L * L) (Finset.sum_le_sum fun c hc ↦ ?_) ?_
  · rw [abs_mul, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (mul_le_mul (ht c hc) (hu c.2.1) (abs_nonneg _) hb)
      (hu c.1) (abs_nonneg _) (by unfold L; positivity))
      (Sides.kernel_bound _ _ hm _) (abs_nonneg _) (by unfold L; positivity)
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (class_count _ _ _ _))
    (by unfold L; positivity)).trans_eq ?_
  unfold L m
  ring

theorem circular_of_totals
    (hc : negligible (fun k ↦ ENNReal.ofReal (Prefix.narrowCost (trial D) k)))
    (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k)
    (ht : ∀ᶠ k in Filter.atTop, ∀ c ∈ indices k, |total D k c| ≤ b k)
    (hn : negligible (fun k ↦ ENNReal.ofReal (b k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  apply (circular_iff D hc).mpr
  let x : Polynomial ℕ := Polynomial.X + 1
  let P := (x+1)*((x+1)*(x^3*x^2+1)) * (2*x+1)^3
  refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul hn P)
  filter_upwards [ht] with k hk
  refine (ENNReal.ofReal_le_ofReal (estimate D k (b k) (hb k) hk)).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
  simp [P,x,half,sourceDimension,scale]

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired
