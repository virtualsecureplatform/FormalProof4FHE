import FormalProof4FHE.LWE.GSWOneCircularReorderBlockBound

/-! # Transferring the block swap estimate to narrow binary LWE -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Extrapolate

variable {d : ℕ → ℕ} (h : ∀ k, d k ≤ dimension k) (D : ∀ k, ViewObserver k)

def tester (k : ℕ) := trial (native k) (publicSamples k) (D k) (Prefix.splitAt (h k))

noncomputable def doubleCost (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (d k) (count k + count k) (narrow k))
    (NoiseFlooding.reduction (fresh k) (tester h D k))

noncomputable def meanChange (k : ℕ) :=
  stepMean (fresh k) (native k) (publicSamples k) (D k) (Prefix.splitAt (h k))

theorem decay_of_bound (hc : negligible (fun k ↦ ENNReal.ofReal (doubleCost h D k)))
    (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k)
    (hb : ∀ k, (f k)^2 ≤ 16*((d k:ℝ)+1) * LearningWithErrors.realAdvantage
      (binary (d k) (count k + count k) (fresh k)) (tester h D k)) :
    negligible (fun k ↦ ENNReal.ofReal (f k)) := by
  have ht : negligible (fun k ↦ ENNReal.ofReal (overhead (count k + count k) k)) := by
    simpa only [Polynomial.eval_add, rowPolynomial_eval] using
      overhead_negligible (rowPolynomial + rowPolynomial)
  have hw : negligible (fun k ↦ ENNReal.ofReal (LearningWithErrors.realAdvantage
      (binary (d k) (count k + count k) (fresh k)) (tester h D k))) := by
    refine negligible_of_le ?_ (negligible_ofReal_add hc ht)
    intro k
    apply ENNReal.ofReal_le_ofReal
    refine (zero_narrow (d k) (narrow k) (wideRadius k) (retries k)
      (narrow_support_bound k) (tester h D k)).trans (add_le_add le_rfl ?_)
    unfold overhead Reduction.loss
    gcongr
    exact Nat.le_add_right _ _
  refine SearchFiber.decay_of_square _ hf ?_
  refine negligible_of_le ?_ (negligible_polynomial_mul hw (16 * (Flip.Original.size+1)))
  intro k
  rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_ofNat,
    Flip.Original.size_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    Nat.cast_mul 16, Nat.cast_ofNat, Nat.cast_add (dimension k), Nat.cast_one]
  apply ENNReal.ofReal_le_ofReal
  refine (hb k).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (Nat.cast_le.mpr (h k)) le_rfl) (by norm_num))
    (by rw [advantage_eq_boolDistAdvantage]; exact abs_nonneg _)

theorem decay (hc : negligible (fun k ↦ ENNReal.ofReal (doubleCost h D k))) :
    negligible (fun k ↦ ENNReal.ofReal
      |residual (fresh k) (native k) (publicSamples k) (D k) (Prefix.splitAt (h k))|) := by
  refine decay_of_bound h D hc _ (fun _ ↦ abs_nonneg _) ?_
  intro k
  rw [sq_abs]
  exact bound (fresh k) (native k) (publicSamples k) (D k) (Prefix.splitAt (h k))

theorem circular_iff_step (hd : ∀ k, 0 < d k)
    (hc : negligible (fun k ↦ ENNReal.ofReal (doubleCost h D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |meanChange h D k|) := by
  let x := fun k ↦ score (real (native k) (dimension k) (publicSamples k) (fresh k)) (D k) -
    score (zero (native k) (dimension k) (publicSamples k) (fresh k)) (D k)
  change negligible (fun k ↦ ENNReal.ofReal |x k|) ↔ _
  have hh : negligible (fun k ↦ ENNReal.ofReal |x k - d k * meanChange h D k|) := by
    refine negligible_of_le ?_ (decay h D hc)
    intro k
    let _ : NeZero (d k) := ⟨(hd k).ne'⟩
    unfold x meanChange
    rw [Block.split]
  rw [Internal.Shuffle.transfer _ _ hh]
  simp only [abs_mul, Nat.abs_cast]
  constructor
  · intro ha
    refine negligible_of_le ?_ ha
    intro k
    apply ENNReal.ofReal_le_ofReal
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hd k)
  · intro hb
    refine negligible_of_le ?_ (negligible_polynomial_mul hb Flip.Original.size)
    intro k
    rw [Flip.Original.size_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h k)) (abs_nonneg _))

def cubic (k : ℕ) := (k+1)^3

theorem fits (k : ℕ) : cubic k ≤ dimension k := by
  rw [← Flip.Original.size_eq]
  simp only [Flip.Original.size, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have h : cubic k ≤ (k+1)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  omega

theorem circular_iff_cubic
    (hc : negligible (fun k ↦ ENNReal.ofReal (doubleCost fits D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |meanChange fits D k|) :=
  circular_iff_step fits D (fun k ↦ by unfold cubic; positivity) hc

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block
