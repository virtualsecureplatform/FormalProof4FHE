import FormalProof4FHE.LWE.GSWOneCircularOverlapFamily

/-! # Whole-table search reduction without a row or digit guess -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Overlap
open Prediction BoundedMoment

variable {q d : ℕ} [NeZero q] (a : ℕ) (χ : ProbComp (ZMod q))
  (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool)
local notation "N" => d.choose 2
local notation "Raw" => BatchTranscript (ZMod q) d (d.choose 2)

def solver (m : ℕ) (X : Raw) := Span.recover m (predictor a K X) Query.basis

noncomputable def chance (m : ℕ) :=
  expectation (Query.joint a χ d) (fun x ↦ (Pr[= x.1 | solver a K m x.2]).toReal)

theorem search_bound (m : ℕ) :
    (bias a χ K)^2 ≤ d / (2:ℝ)^m + (4 * 2^m : ℝ) * chance a χ K m := by
  rw [bias, sq_abs]
  refine (Query.jensen _ _).trans ?_
  unfold chance
  rw [← expectation_const_mul, ← expectation_const (Query.joint a χ d) ((d : ℝ) / 2^m),
    ← expectation_add]
  exact Span.mono_E _ fun x ↦ Span.recovery_bound m (predictor a K x.2) (Query.form x.1)
    Query.basis x.1 (Query.form_basis x.1)

theorem finite {r : ℕ} (hq : q = 2^r) (hd : d < 2^a) (m : ℕ) :
    (Triangle.source a χ d >>= K).boolDistAdvantage (($ᵗ Raw) >>= K) ≤
      LearningWithErrors.realAdvantage (binary d N χ) (High.reduction a K) +
      (d+1:ℝ) * Real.sqrt (d / (2:ℝ)^m + (4 * 2^m : ℝ) * chance a χ K m) := by
  have hs := Real.sqrt_le_sqrt (search_bound a χ K m)
  rw [Real.sqrt_sq (show 0 ≤ bias a χ K from abs_nonneg _)] at hs
  exact (sub_le_iff_le_add.mp (abs_le.mp (comparison a χ K hq hd)).2).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (by positivity)))

section Family
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {d : ℕ → ℕ}
  (e : ∀ k, Fin (d k) ⊕ Fin (dimension k - d k) ≃ Fin (dimension k))
  (D : ∀ k, ViewObserver k)

noncomputable def recovery (p k : ℕ) :=
  chance (cutoff k) (narrow k) (High.observer e D k) (Query.depth p k)

theorem circular_of_search
    (lo : ∀ᶠ k in Filter.atTop, Core.width k ≤ d k) (hi : ∀ k, d k ≤ dimension k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hb : negligible (fun k ↦ ENNReal.ofReal (High.binaryCost e D k)))
    (hr : ∀ p, negligible (fun k ↦ ENNReal.ofReal (recovery e D p k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  apply (circular_iff_overlap e D lo hi hz hb).mpr
  have hy : negligible (fun k ↦ ENNReal.ofReal (residual e D k / 2)) := by
    refine Query.decay hi _ (recovery e D) (fun _ ↦ div_nonneg (abs_nonneg _) (by norm_num))
      ?_ ?_ hr
    · intro p k
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    · intro p k
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact search_bound (cutoff k) (narrow k) (High.observer e D k) (Query.depth p k)
  refine negligible_of_le ?_ (negligible_ofReal_add hy hy)
  intro k
  apply ENNReal.ofReal_le_ofReal
  linarith

end Family
end FormalProof4FHE.LWE.GSWOneCircular.Overlap
