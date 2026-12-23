import FormalProof4FHE.LWE.GSWOneCircularSpectrum

/-! # Narrow binary LWE controls any selected Walsh coefficient -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Parity
open Prediction Security Restriction RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable (D : ∀ k, ViewObserver k) (z : ∀ k, Bits (dimension k))

def testFamily (k : ℕ) :=
  walshTest (halves k) (native k) (publicSamples k) (D k) (z k)

noncomputable def spectrum (k : ℕ) :=
  coefficient (fresh k) (native k) (publicSamples k) (D k)

theorem negligible_coefficient
    (h : negligible (fun k ↦ ENNReal.ofReal (Prefix.narrowCost (testFamily D z) k))) :
    negligible (fun k ↦ ENNReal.ofReal |spectrum D k (z k)|) := by
  simp only [spectrum, coefficient_cost (halves _)]
  exact Prefix.twice_negligible (testFamily D z) h

/-- The quantifier on z allows nonuniform advice. No enumeration is part of the LWE test. -/
theorem circular_of_sparse_approximation
    (h : ∀ a, negligible (fun k ↦ ENNReal.ofReal (Prefix.narrowCost (testFamily D a) k)))
    (S : ∀ k, Finset (Bits (dimension k))) (P : Polynomial ℕ)
    (hc : ∀ k, (S k).card ≤ P.eval k)
    (hr : negligible (fun k ↦ ENNReal.ofReal |∑ a ∈ (S k)ᶜ, spectrum D k a|)) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) := by
  have mx (k : ℕ) : ∃ a, ∀ b, |spectrum D k b| ≤ |spectrum D k a| := by
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ
      (fun b ↦ |spectrum D k b|) Finset.univ_nonempty
    exact ⟨a, fun b ↦ ha b (Finset.mem_univ b)⟩
  choose a ha using mx
  have hs : negligible (fun k ↦ ENNReal.ofReal |∑ b ∈ S k, spectrum D k b|) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul (negligible_coefficient D a (h a)) P)
    intro k
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (s := S k) (fun b _ ↦ ha k b)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc k)) (abs_nonneg _)
  refine negligible_of_le ?_ (negligible_ofReal_add hs hr)
  intro k
  apply ENNReal.ofReal_le_ofReal
  rw [inversion]
  change |∑ b, spectrum D k b| ≤ _
  rw [← Finset.sum_add_sum_compl (S k)]
  exact abs_add_le _ _

end FormalProof4FHE.LWE.GSWOneCircular.Parity
