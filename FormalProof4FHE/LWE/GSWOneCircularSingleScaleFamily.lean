import FormalProof4FHE.LWE.GSWOneCircularSingleScaleGame

/-! # A single-weight distributional obligation at the reusable parameters -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.SingleScale
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem tolerance_bound (k : ℕ) (hk : 7 ≤ k) : narrowPrecision k ≤ tolerance k := by
  have h : 8 ≤ scale k := by unfold scale; omega
  calc
    _ ≤ (2 ^ scale k) ^ 4 := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    _ = 2 ^ (scale k * 4) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
      have : 8 * scale k ≤ scale k ^ 2 := by nlinarith
      omega)

theorem compare_five (A B C U Z : ProbComp Bool) :
    |A.boolDistAdvantage Z - B.boolDistAdvantage C| ≤
      A.boolDistAdvantage B + (C.boolDistAdvantage U + Z.boolDistAdvantage U) := by
  unfold ProbComp.boolDistAdvantage
  apply (abs_abs_sub_abs_le _ _).trans
  have he (x y z w v : ℝ) : |x - v - (y - z)| ≤ |x - y| + (|z - w| + |v - w|) := by
    rw [show x - v - (y - z) = (x - y) + ((z - w) - (v - w)) by ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
  exact he _ _ _ _ _

variable (D : ∀ k, ViewObserver k)

def run (k : ℕ) := experiment (cutoff k) (narrow k) (wideRadius k) (retries k)
  (native k) (publicSamples k) (D k)

noncomputable def gap (k : ℕ) := (run D k true).boolDistAdvantage (run D k false)

def plainTest (k : ℕ) :=
  Reduction.reduce (Product.compiler (native k) (publicSamples k) (cutoff k) read)
    (wideRadius k) (retries k)
    (liftObserver (native k) (dimension k) (publicSamples k) (D k))

noncomputable def plainCost (k : ℕ) :=
  LearningWithErrors.realAdvantage
    (binary (dimension k) (dimension k * dimension k + count k) (narrow k)) (plainTest D k)

noncomputable def fullGap (k : ℕ) :=
  advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k)

theorem comparison (k : ℕ) (hk : 7 ≤ k) :
    |fullGap D k - gap D k| ≤ overhead (count k) k +
      (plainCost D k + (zeroCost D k + overhead (count k) k)) := by
  refine (compare_five _ _ _ (ideal (native k) (dimension k) (publicSamples k) >>= D k) _).trans
    (add_le_add ?_ (add_le_add ?_ ?_))
  · exact active_le (cutoff k) (narrow k) (wideRadius k) (retries k)
      (native k) (publicSamples k) (D k) (tolerance k) (narrowPrecision k) rfl
      (Product.scale_bound k (by omega)) (narrow_support_bound k) (tolerance_bound k hk)
  · exact (plain_eq (cutoff k) (narrow k) (wideRadius k) (retries k)
      (native k) (publicSamples k) (D k)).le
  · rw [zero_advantage]
    refine (zero_narrow (dimension k) (narrow k) (wideRadius k) (retries k)
      (narrow_support_bound k) _).trans (add_le_add le_rfl ?_)
    unfold overhead Reduction.loss
    gcongr
    exact Nat.le_add_right _ _

theorem circular_iff_single_scale
    (hp : negligible (fun k ↦ ENNReal.ofReal (plainCost D k)))
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k))) :
    negligible (fun k ↦ ENNReal.ofReal (fullGap D k)) ↔
    negligible (fun k ↦ ENNReal.ofReal (gap D k)) := by
  have h : negligible (fun k ↦ ENNReal.ofReal |fullGap D k - gap D k|) := by
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add native_overhead_negligible
      (negligible_ofReal_add hp (negligible_ofReal_add hz native_overhead_negligible)))
    filter_upwards [Filter.eventually_ge_atTop 7] with k hk
    exact ENNReal.ofReal_le_ofReal (comparison D k hk)
  constructor
  · intro hf
    refine negligible_of_le ?_ (negligible_ofReal_add hf h)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [neg_le_abs (fullGap D k - gap D k)])
  · intro hg
    refine negligible_of_le ?_ (negligible_ofReal_add hg h)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (fullGap D k - gap D k)])

end FormalProof4FHE.LWE.GSWOneCircular.SingleScale
