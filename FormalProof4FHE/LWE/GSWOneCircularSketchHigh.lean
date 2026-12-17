import FormalProof4FHE.LWE.GSWOneCircularSketchInteraction

/-! # A statistical cutoff on the original, unrestricted stored-key game -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Sketch
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Interaction Internal.Shuffle

variable (χ : ∀ k, ProbComp (ZMod (modulus k))) (D : ∀ k, ViewObserver k)
  (base : ∀ k, Mask (modulus k) (dimension k) (count k) → Vec (modulus k) (count k))

noncomputable def response (k : ℕ) :=
  gap (χ k) (signal (n := dimension k) (native k) (publicSamples k))
    (liftObserver (native k) (dimension k) (publicSamples k) (D k)) (base k)

noncomputable def tail (k : ℕ) :=
  ∑ S ∈ Finset.univ \ small (count k) (scale k ^ 3), coeff (response χ D base k) S

noncomputable def full (k : ℕ) :=
  advantage (native k) (dimension k) (publicSamples k) (χ k) (D k)

theorem cost_bound : ∀ᶠ k in Filter.atTop,
    (((count k:ℝ)+1)*2)^(scale k ^ 3) *
      Real.sqrt ((modulus k:ℝ)^(scale k ^ 3) / (2:ℝ)^dimension k) ≤ (1/2:ℝ)^k := by
  filter_upwards [eventually_polynomial_lt ((rowPolynomial + 1)*2), Filter.eventually_ge_atTop 3]
    with k h hk
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_ofNat,
    rowPolynomial_eval] at h
  simpa only [Security.count, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
    adaptive_margin k (scale k ^ 3) _ hk le_rfl h.le

theorem low_mass : ∀ᶠ k in Filter.atTop,
    ∑ S ∈ small (count k) (scale k ^ 3), |coeff (response χ D base k) S| ≤ (1/2:ℝ)^k := by
  filter_upwards [cost_bound] with k h
  exact (low_bound (χ k) (signal (native k) (publicSamples k))
    (liftObserver (native k) (dimension k) (publicSamples k) (D k)) (base k) _).trans h

theorem difference :
    negligible (fun k ↦ ENNReal.ofReal |full χ D k - (|tail χ D base k|)|) := by
  refine negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible
  filter_upwards [cost_bound] with k h
  apply ENNReal.ofReal_le_ofReal
  rw [full, raw_advantage]
  exact (abs_abs_sub_abs_le _ _).trans ((split_bound (χ k)
    (signal (native k) (publicSamples k)) (liftObserver (native k) (dimension k)
      (publicSamples k) (D k)) (base k) (scale k ^ 3)).trans h)

theorem circular_iff_high :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (χ k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |tail χ D base k|) := by
  have h := difference χ D base
  change negligible (fun k ↦ ENNReal.ofReal (full χ D k)) ↔ _
  constructor
  · intro hf
    refine negligible_of_le ?_ (negligible_ofReal_add hf h)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [neg_le_abs (full χ D k - |tail χ D base k|)])
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add ht h)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (full χ D k - |tail χ D base k|)])

end FormalProof4FHE.LWE.GSWOneCircular.Sketch
