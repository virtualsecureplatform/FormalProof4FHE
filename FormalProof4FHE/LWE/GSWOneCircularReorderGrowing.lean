import FormalProof4FHE.LWE.GSWOneCircularReorderLocal

/-! # One growing cutoff for every local restriction of the original key -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Diagonal
open Prediction Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Extrapolate

variable {d : ℕ → ℕ} (h : ∀ k, d k ≤ dimension k) (D : ∀ k, ViewObserver k)



def affordable (k r : ℕ) : Prop :=
  (((dimension k * 2 + 1)^r : ℕ) : ℝ) * Summary.spread h D k ≤ 1

noncomputable def cutoff (k : ℕ) :=
  Nat.findGreatest (fun r ↦ (((dimension k * 2 + 1)^r : ℕ) : ℝ) * Summary.spread h D k ≤ 1) k

theorem eventually_affordable (hc : negligible (fun k ↦ ENNReal.ofReal (doubleCost h D k)))
    (r : ℕ) : ∀ᶠ k in Filter.atTop, affordable h D k r := by
  let P : Polynomial ℕ := (Flip.Original.size * 2 + 1)^r
  have hz := negligible_polynomial_mul (Summary.decay h D hc) P 0
  simp only [pow_zero,one_mul] at hz
  filter_upwards [hz.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < 1 by norm_num))] with k hk
  have he : P.eval k = (dimension k * 2 + 1)^r := by
    simp [P,Flip.Original.size_eq]
  change ((P.eval k : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Summary.spread h D k) < 1 at hk
  rw [he,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_lt_one] at hk
  exact hk.le

theorem growing (hc : negligible (fun k ↦ ENNReal.ofReal (doubleCost h D k))) :
    Filter.Tendsto (cutoff h D) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop.2 fun r ↦ ?_
  filter_upwards [eventually_affordable h D hc r,Filter.eventually_ge_atTop r] with k hk hkr
  unfold cutoff
  exact Nat.le_findGreatest hkr hk

noncomputable def high (k : ℕ) :=
  residualAt h D (fun i ↦ localSpace (Prefix.splitAt (h i)) (cutoff h D i)) k

theorem error (k : ℕ) (ha : affordable h D k 0) :
    ((score (real (native k) (dimension k) (publicSamples k) (fresh k)) (D k) -
      score (zero (native k) (dimension k) (publicSamples k) (fresh k)) (D k)) -
      high h D k)^2 ≤ Summary.spread h D k := by
  have hs : affordable h D k (cutoff h D k) := by
    unfold affordable at ha ⊢
    unfold cutoff
    exact Nat.findGreatest_spec (P := fun r ↦ (((dimension k * 2 + 1)^r : ℕ) : ℝ) *
      Summary.spread h D k ≤ 1) (Nat.zero_le k) ha
  let U := localSpace (Prefix.splitAt (h k)) (cutoff h D k)
  have hn : 0 ≤ Summary.spread h D k := Real.sqrt_nonneg _
  refine (comparison (fresh k) (native k) (publicSamples k) (D k)
    (Prefix.splitAt (h k)) U).trans ?_
  change (𝔼 s, (Module.finrank ℝ (U s):ℝ)) * (Summary.spread h D k)^2 ≤ _
  rw [sq,← mul_assoc]
  apply mul_le_of_le_one_left hn
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hn) hs
  exact Finset.expect_le Finset.univ_nonempty fun s _ ↦ Nat.cast_le.mpr (dimension_bound _ _)

theorem circular_iff_high (hc : negligible (fun k ↦ ENNReal.ofReal (doubleCost h D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |high h D k|) := by
  let x := fun k ↦ score (real (native k) (dimension k) (publicSamples k) (fresh k)) (D k) -
    score (zero (native k) (dimension k) (publicSamples k) (fresh k)) (D k)
  change negligible (fun k ↦ ENNReal.ofReal |x k|) ↔ _
  apply Internal.Shuffle.transfer
  refine SearchFiber.decay_of_square _ (fun _ ↦ abs_nonneg _) ?_
  refine negligible_of_eventuallyLE ?_ (Summary.decay h D hc)
  filter_upwards [eventually_affordable h D hc 0] with k hk
  rw [sq_abs]
  exact ENNReal.ofReal_le_ofReal (error h D k hk)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Diagonal
