import FormalProof4FHE.LWE.GSWOneCircularStoredParitySearch

/-! # Native fresh-key one-wayness suffices under the zero-branch LWE bound -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (D : ∀ k, ViewObserver k)

noncomputable def bias (k : ℕ) :=
  |signedBias (cutoff k) (fresh k) (native k) (publicSamples k) (D k)|

noncomputable def recovery (p k : ℕ) :=
  chance (cutoff k) (fresh k) (native k) (publicSamples k) (D k) (Query.depth p k)

theorem circular_iff_bias
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (bias D k)) := by
  have hw := Restriction.wide_negligible (r := dimension)
    (fun k ↦ liftObserver (native k) (dimension k) (publicSamples k) (D k)) hz
  let x := fun k ↦ advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k)
  let y := fun k ↦ (dimension k + 1:ℝ) * bias D k
  have he : negligible (fun k ↦ ENNReal.ofReal |x k - y k|) := by
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add native_overhead_negligible hw)
    filter_upwards [Filter.eventually_ge_atTop 7] with k hk
    apply ENNReal.ofReal_le_ofReal
    refine (comparison (cutoff k) (native k) (publicSamples k) (D k) (wideRadius k)
      (retries k) (r := scale k ^ 2) (by simp [modulus]) (Overlap.room k hk)).trans ?_
    refine add_le_add ?_ le_rfl
    unfold overhead Reduction.loss
    have h : 2 ^ cutoff k ≤ narrowPrecision k + weight k := Nat.le_add_left _ _
    gcongr
  have hx (k : ℕ) : |x k| = x k := abs_of_nonneg (abs_nonneg _)
  have hy (k : ℕ) : |y k| = y k := abs_of_nonneg
    (mul_nonneg (by positivity) (abs_nonneg _))
  have ht := Internal.Shuffle.transfer x y he
  simp only [hx, hy] at ht
  refine ht.trans ?_
  constructor
  · intro ha
    refine negligible_of_le ?_ ha
    intro k
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (abs_nonneg _) (by simp))
  · intro hb
    refine negligible_of_le ?_ (negligible_polynomial_mul hb (size + 1))
    intro k
    rw [Polynomial.eval_add, Polynomial.eval_one, size_eq, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one]

theorem circular_of_search
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hr : ∀ p, negligible (fun k ↦ ENNReal.ofReal (recovery D p k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  apply (circular_iff_bias D hz).mpr
  have hy : negligible (fun k ↦ ENNReal.ofReal (bias D k / 2)) := by
    refine Query.decay (d := dimension) (fun k ↦ le_rfl) _ (recovery D)
      (fun _ ↦ div_nonneg (abs_nonneg _) (by norm_num)) ?_ ?_ hr
    · intro p k
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    · intro p k
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact search_bound (cutoff k) (fresh k) (native k) (publicSamples k) (D k) (Query.depth p k)
  refine negligible_of_le ?_ (negligible_ofReal_add hy hy)
  intro k
  apply ENNReal.ofReal_le_ofReal
  linarith

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity
