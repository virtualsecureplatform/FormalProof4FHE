import FormalProof4FHE.LWE.GSWOneCircularSearchEnergy

/-! # Comparing recovery at the true key with the mean square over hidden-bit guesses -/

open OracleComp Filter
open scoped FormalProof4FHE ENNReal Topology

namespace FormalProof4FHE.LWE.GSWOneCircular.SearchFiber
open Prediction BoundedMoment SearchSpectrum

theorem cauchy {A : Type} [Fintype A] (P : ProbComp A) (f g : A → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hz : ∀ x, g x = 0 → f x = 0) :
    (expectation P f)^2 ≤ expectation P g * expectation P (fun x ↦ (f x)^2 / g x) := by
  let w := fun x ↦ (Pr[= x | P]).toReal
  have hw (x) : 0 ≤ w x := ENNReal.toReal_nonneg
  have he (x) : Real.sqrt (w x * g x) * (Real.sqrt (w x) * (f x / Real.sqrt (g x))) =
      w x * f x := by
    by_cases h : g x = 0
    · simp [hz x h]
    rw [Real.sqrt_mul (hw x), mul_mul_mul_comm, Real.mul_self_sqrt (hw x),
      mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (hg x) (Ne.symm h)))]
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x ↦ Real.sqrt (w x * g x))
    (fun x ↦ Real.sqrt (w x) * (f x / Real.sqrt (g x)))
  simp only [he, Real.sq_sqrt (mul_nonneg (hw _) (hg _)), mul_pow, div_pow,
    Real.sq_sqrt (hw _), Real.sq_sqrt (hg _)] at hh
  exact hh

variable {q h l d : ℕ} [NeZero q] (e : Fin h ⊕ Fin l ≃ Fin d)
  (a : ℕ) (χ : ProbComp (ZMod q))
  (S : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp (Bits d))
local notation "N" => d.choose 2
local notation "Draw" => Bits d × BatchTranscript (ZMod q) d (d.choose 2)

noncomputable def ratio (x : Draw) :=
  (∑ u, group e a S x u)^2 / energy e a S x

noncomputable def meanRatio :=
  expectation (Pair.instanceDraw d N χ) (ratio e a S)

theorem ratio_bound :
    (expectation (Query.joint a χ d) (fun x ↦ (Pr[= x.1 | S x.2]).toReal))^2 ≤
      expectation (Pair.instanceDraw d N χ) (energy e a S) * meanRatio e a χ S := by
  rw [expectation_congr_evalDist (diagonal (d := d) a χ), expectation_map]
  simp only [← grouped e a S]
  apply cauchy
  · exact fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · intro x hx
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ ↦ sq_nonneg (group e a S x u))).mp hx
    exact Finset.sum_eq_zero fun u hu ↦ sq_eq_zero_iff.mp (he u hu)

theorem decay_of_square (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k)
    (hs : negligible (fun k ↦ ENNReal.ofReal ((f k)^2))) :
    negligible (fun k ↦ ENNReal.ofReal (f k)) := by
  rw [negligible_ofReal_iff hf]
  intro p
  have ht := (negligible_ofReal_iff (fun k ↦ sq_nonneg (f k))).mp hs (p*2)
  simp only [pow_mul, ← mul_pow] at ht
  simpa only [Real.sqrt_zero, Real.sqrt_sq (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (hf _))]
    using ht.sqrt

omit [NeZero q] in
theorem ratio_eq (x : Draw) :
    ratio e a S x =
      (Pr[= x.1 | S (SearchSpectrum.insert a x.1 x.2)]).toReal ^ 2 /
        ((∑ w, (response a S x (Parity.extendMask e w))^2) / (Fintype.card (Bits h) : ℝ)) := by
  rw [ratio, grouped, energy]
  simp only [restrict]
  rw [parseval (fun w ↦ response a S x (Parity.extendMask e w))]

section Family
open High Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {d h m l : ℕ → ℕ}
  (E : ∀ k, Fin (m k) ⊕ Fin (l k) ≃ Fin (d k))
  (ord : ∀ k, Fin (d k) ⊕ Fin (dimension k - d k) ≃ Fin (dimension k))
  (D : ∀ k, ViewObserver k) (hh : ∀ k, h k ≤ d k)

theorem circular_of_meanRatio
    (lo : ∀ᶠ k in atTop, Core.width k ≤ d k) (hi : ∀ k, d k ≤ dimension k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hb : negligible (fun k ↦ ENNReal.ofReal (suffixCost ord D hh k)))
    (hv : ∀ p, negligible (fun k ↦ ENNReal.ofReal (SearchFiber.cost E (family ord D h p) k)))
    (P : ℕ → Polynomial ℕ)
    (hr : ∀ p, ∀ᶠ k in atTop, meanRatio (E k) (cutoff k) (narrow k) (family ord D h p k) ≤
      ↑((P p).eval k : ℕ)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  apply Query.circular_of_search ord D hh lo hi hz hb
  intro p
  refine decay_of_square (Query.recovery ord D h p) ?_ ?_
  · intro k
    unfold Query.recovery Query.chance expectation
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  refine negligible_of_eventuallyLE ?_
    (negligible_polynomial_mul (energy_negligible E (family ord D h p) (hv p)) (P p))
  filter_upwards [hr p] with k hk
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm]
  refine (ratio_bound (E k) (cutoff k) (narrow k) (family ord D h p k)).trans
    (mul_le_mul_of_nonneg_left hk ?_)
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end Family

end FormalProof4FHE.LWE.GSWOneCircular.SearchFiber
