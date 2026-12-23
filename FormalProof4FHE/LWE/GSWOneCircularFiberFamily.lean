import FormalProof4FHE.LWE.GSWOneCircularFiberGame
import FormalProof4FHE.LWE.GSWOneCircularDifferenceFamily

/-! # Removing polynomially many full fibers at the reusable parameters -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Parity
open Prediction Restriction Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

abbrev Width (k : ℕ) := Extrapolate.dim k
abbrev Rest (k : ℕ) := dimension k - Width k
abbrev Order (k : ℕ) := Fin (Width k) ⊕ Fin (Rest k) ≃ Fin (dimension k)

def naturalOrder (k : ℕ) : Order k := Prefix.splitAt (Extrapolate.fits k)

def pairs (k : ℕ) : Fin (scale k ^ 3) ⊕ Fin (scale k ^ 3) ≃ Fin (Width k) :=
  finSumFinEquiv.trans (finCongr (by simp [Width, Extrapolate.dim, two_mul]))

theorem fiber_sizes (k : ℕ) :
    Fintype.card (Bits (Width k)) = 2^(2 * scale k ^ 3) ∧
    Fintype.card (Bits (Rest k)) = 2^(2 * scale k ^ 5 - 2 * scale k ^ 3) := by
  have card (j : ℕ) : Fintype.card (Bits j) = 2^j := by
    unfold Bits
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [card, card]
  simp [Rest, Width, Extrapolate.dim, dimension,
    RecursiveFeatureBootstrapParameters.dimension, RecursiveFeaturePublicKeyParameters.dimension,
    binaryDimension]

variable (E : ∀ k, Order k) (D : ∀ k, ViewObserver k) (a : ∀ k, Bits (Width k))

def fiberReduction (k : ℕ) :=
  fiberTest (E k) (pairs k) (native k) (publicSamples k) (D k) (a k)

noncomputable def groups (k : ℕ) :=
  fiber (E k) (fresh k) (native k) (publicSamples k) (D k)

theorem negligible_fiber
    (h : negligible (fun k ↦ ENNReal.ofReal (Prefix.narrowCost (fiberReduction E D a) k))) :
    negligible (fun k ↦ ENNReal.ofReal |groups E D k (a k)|) := by
  simp only [groups, fiber_cost _ (pairs _)]
  exact Prefix.twice_negligible (fiberReduction E D a) h

/-- The index attaining the largest group may depend nonuniformly on k. -/
theorem negligible_groups
    (h : ∀ z, negligible (fun k ↦ ENNReal.ofReal (Prefix.narrowCost (fiberReduction E D z) k)))
    (S : ∀ k, Finset (Bits (Width k))) (P : Polynomial ℕ)
    (hc : ∀ k, (S k).card ≤ P.eval k) :
    negligible (fun k ↦ ENNReal.ofReal |∑ b ∈ S k, groups E D k b|) := by
  have mx (k : ℕ) : ∃ z, ∀ b, |groups E D k b| ≤ |groups E D k z| := by
    obtain ⟨z, _, hz⟩ := Finset.exists_max_image Finset.univ
      (fun b ↦ |groups E D k b|) Finset.univ_nonempty
    exact ⟨z, fun b ↦ hz b (Finset.mem_univ b)⟩
  choose z hz using mx
  refine negligible_of_le ?_ (negligible_polynomial_mul (negligible_fiber E D z (h z)) P)
  intro k
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (s := S k) (fun b _ ↦ hz k b)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc k)) (abs_nonneg _)

theorem circular_iff_fiber_tail
    (h : ∀ z, negligible (fun k ↦ ENNReal.ofReal (Prefix.narrowCost (fiberReduction E D z) k)))
    (S : ∀ k, Finset (Bits (Width k))) (P : Polynomial ℕ)
    (hc : ∀ k, (S k).card ≤ P.eval k) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |∑ b ∈ (S k)ᶜ, groups E D k b|) := by
  have hs := negligible_groups E D h S P hc
  have he (k : ℕ) :
      advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) =
        |(∑ b ∈ S k, groups E D k b) + ∑ b ∈ (S k)ᶜ, groups E D k b| := by
    rw [Finset.sum_add_sum_compl]
    exact grouped (E k) _ _ _ (D k)
  constructor
  · intro ha
    refine negligible_of_le ?_ (negligible_ofReal_add ha hs)
    intro k
    apply ENNReal.ofReal_le_ofReal
    rw [he]
    simpa only [add_sub_cancel_left] using abs_sub
      ((∑ b ∈ S k, groups E D k b) + ∑ b ∈ (S k)ᶜ, groups E D k b)
      (∑ b ∈ S k, groups E D k b)
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add hs ht)
    intro k
    apply ENNReal.ofReal_le_ofReal
    rw [he]
    exact abs_add_le _ _

end FormalProof4FHE.LWE.GSWOneCircular.Parity
