import FormalProof4FHE.LWE.GSWOneCircularSlotFamily

/-! # Adaptive choice of a late probe and a full-dimension specialization -/

open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Slot
open High Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters BoundedMoment

variable {q d : ℕ} [NeZero q] (a h L : ℕ)
  (K : Exterior.Table q d → ProbComp Bool) (χ : ProbComp (ZMod q))

noncomputable def selected (pick : Draw q d → Index h L) :=
  expectation (Query.joint a χ d) (fun x ↦ |corr a h K x (pick x)|)

theorem selected_le (t : ℕ) (pick : Draw q d → Index h L) (hp : ∀ x, late h t (pick x)) :
    selected a h L K χ pick ≤ Real.sqrt (mean a h L K χ t) := by
  have he : (selected a h L K χ pick)^2 ≤ mean a h L K χ t := by
    refine (Query.jensen _ _).trans (Span.mono_E _ ?_)
    intro x
    rw [sq_abs]
    exact slot_le a h L K t x (pick x) (hp x)
  have hs := Real.sqrt_le_sqrt he
  rw [Real.sqrt_sq_eq_abs] at hs
  exact (le_abs_self _).trans hs

section Family

def width (c k : ℕ) := dimension k - c * Nat.log 2 (k+1)

theorem width_le (c k : ℕ) : width c k ≤ dimension k := Nat.sub_le _ _

theorem polynomial (c k : ℕ) :
    2^(dimension k - width c k) ≤ ((Polynomial.X + 1)^c : Polynomial ℕ).eval k := by
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  refine le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show dimension k - width c k ≤ c * Nat.log 2 (k+1) by unfold width; omega)) ?_
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)) c

def full (k : ℕ) := Prefix.splitAt (le_refl (dimension k))
theorem same (k : ℕ) : dimension k ≤ dimension k := le_rfl

variable (D : ∀ k, ViewObserver k) (c : ℕ)
  (hv : ∀ p, negligible (fun k ↦ ENNReal.ofReal
    (cost full D same (width_le c) dimension p k)))

include hv in
theorem adaptive_negligible
    (pick : ∀ k, Draw (modulus k) (dimension k) → Index (dimension k) (digits k))
    (hp : ∀ k x, late (dimension k) (width c k) (pick k x)) :
    negligible (fun k ↦ ENNReal.ofReal (selected (cutoff k) (dimension k) (digits k)
      (High.observer full D k) (narrow k) (pick k))) := by
  refine negligible_of_le ?_ (late_negligible full D same (width_le c) same hv same _
    (polynomial c))
  exact fun k ↦ ENNReal.ofReal_le_ofReal (selected_le _ _ _ _ _ _ _ (hp k))

include hv in
theorem circular_iff_band
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hb : negligible (fun k ↦ ENNReal.ofReal (suffixCost full D same k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (residual full D dimension (width c) k)) :=
  circular_iff_early full D same (width_le c) same hv same _ (polynomial c)
    (Filter.Eventually.of_forall fun _ ↦ min_le_left _ _) hz hb

end Family
end FormalProof4FHE.LWE.GSWOneCircular.Slot
