import FormalProof4FHE.LWE.GSWOneCircularBodyGrid

/-! # Joint statistical and computational cutoff for the stored GSW game -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.BodyGrid
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Restriction

variable {d l N : ℕ → ℕ}
  (E : ∀ k, Fin (N k) → Fin (d k) ⊕ Fin (l k) ≃ Fin (dimension k))
  (D : ∀ k, ViewObserver k)
  (base : ∀ k, Sketch.Mask (modulus k) (dimension k) (count k) →
    Sketch.Vec (modulus k) (count k)) (r : ℕ → ℕ)

def mainTest (k : ℕ) :=
  test (r k) (left (native k) (publicSamples k) (E k) (D k) (base k))

def zeroTest (k : ℕ) :=
  test (r k) (right (native k) (publicSamples k) (E k) (D k) (base k))

noncomputable def cost {m : ℕ → ℕ}
    (T : ∀ k, BatchTranscript (ZMod (modulus k)) (m k) (count k) → ProbComp Bool) (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (m k) (count k) (narrow k))
    (NoiseFlooding.reduction (fresh k) (T k))

noncomputable def remainder (k : ℕ) :=
  ∑ j ∈ Finset.Icc (r k) (N k),
    total (native k) (publicSamples k) (E k) (D k) (base k) (fresh k) (scale k ^ 3) j *
      Sides.kernel 1 (r k) (N k) j

theorem comparison (P : Polynomial ℕ)
    (hp : ∀ᶠ k in Filter.atTop, r k ≤ P.eval k)
    (hr : ∀ᶠ k in Filter.atTop, r k ^ 2 ≤ N k)
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost (mainTest E D base r) k)))
    (hz : negligible (fun k ↦ ENNReal.ofReal (cost (zeroTest E D base r) k))) :
    negligible (fun k ↦ ENNReal.ofReal |advantage (native k) (dimension k) (publicSamples k)
      (fresh k) (D k) - abs (remainder E D base r k)|) := by
  have h₁ := wide_negligible (r := d) (mainTest E D base r) hc
  have h₂ := wide_negligible (r := dimension) (zeroTest E D base r) hz
  let Q : Polynomial ℕ := 2 * (2*P + 1)
  refine negligible_of_eventuallyLE ?_ (negligible_add
    (negligible_polynomial_mul (negligible_ofReal_add h₁ h₂) Q)
    DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [hp,hr,Sketch.low_mass fresh D base] with k hk hn hl
  unfold remainder
  rw [← grouped (native k) (publicSamples k) (E k) (D k) (base k) (fresh k) (r k) hn]
  refine (ENNReal.ofReal_le_ofReal (bound (native k) (publicSamples k) (E k)
    (D k) (base k) (fresh k) (r k) hn (scale k ^ 3))).trans ?_
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ (ENNReal.ofReal_le_ofReal hl))
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hu : Sides.factor (r k) ≤ Q.eval k := by
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_ofNat, Sides.factor]
    omega
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (by positivity)

theorem circular_iff_remainder (P : Polynomial ℕ)
    (hp : ∀ᶠ k in Filter.atTop, r k ≤ P.eval k)
    (hr : ∀ᶠ k in Filter.atTop, r k ^ 2 ≤ N k)
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost (mainTest E D base r) k)))
    (hz : negligible (fun k ↦ ENNReal.ofReal (cost (zeroTest E D base r) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remainder E D base r k|) := by
  have he := comparison E D base r P hp hr hc hz
  constructor
  · intro hf
    refine negligible_of_le ?_ (negligible_ofReal_add hf he)
    intro k
    apply ENNReal.ofReal_le_ofReal
    linarith [neg_le_abs (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        abs (remainder E D base r k))]
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add ht he)
    intro k
    apply ENNReal.ofReal_le_ofReal
    linarith [le_abs_self (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        abs (remainder E D base r k))]


noncomputable def mass (k : ℕ) :=
  ∑ j ∈ Finset.Icc (r k) (N k),
    |total (native k) (publicSamples k) (E k) (D k) (base k) (fresh k) (scale k ^ 3) j|

theorem circular_of_mass (P : Polynomial ℕ)
    (hp : ∀ᶠ k in Filter.atTop, r k ≤ P.eval k)
    (hr : ∀ᶠ k in Filter.atTop, r k ^ 2 ≤ N k)
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost (mainTest E D base r) k)))
    (hz : negligible (fun k ↦ ENNReal.ofReal (cost (zeroTest E D base r) k)))
    (ht : negligible (fun k ↦ ENNReal.ofReal (mass E D base r k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  rw [circular_iff_remainder E D base r P hp hr hc hz]
  refine negligible_of_le ?_ ht
  intro k
  apply ENNReal.ofReal_le_ofReal
  unfold remainder mass
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Sides.kernel_unit _ _ _ _)

end FormalProof4FHE.LWE.GSWOneCircular.BodyGrid
