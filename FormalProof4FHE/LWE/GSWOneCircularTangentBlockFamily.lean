import FormalProof4FHE.LWE.GSWOneCircularTangentBlock

/-! # Adaptive truncation of the shared vector for the original stored key -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Path.Block
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Recycle Prediction

variable {h : ℕ → ℕ} (hh : ∀ k, h k ≤ dimension k) (D : ∀ k, ViewObserver k)
  (J : ∀ k, Bits (dimension k) → Vec (modulus k) (dimension k) → Fin (dimension k-h k+1))

noncomputable def expense (k : ℕ) :=
  cost (narrow k) (hh k) (cutoff k) (High.observer Slot.full D k)

noncomputable def anchor (k : ℕ) :=
  selected (narrow k) (cutoff k) (High.observer Slot.full D k) (J k)

noncomputable def residual (k : ℕ) :=
  let b := Twin.bias (narrow k) (cutoff k) (High.observer Slot.full D k)
  𝔼 s, 𝔼 w, (b s 0 - b s (keep (J k s w).val w))

theorem difference (k : ℕ) :
    Tangent.response D k - residual D J k = anchor D J k := by
  simp only [residual, Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty,
    Twin.marginal]
  exact sub_sub_cancel _ _

theorem decay (hc : negligible (fun k ↦ ENNReal.ofReal (expense hh D k))) :
    negligible (fun k ↦ ENNReal.ofReal |anchor D J k|) := by
  apply Joint.decay
  let P : Polynomial ℕ := (2 * (Polynomial.X+1)^5+1)*4
  refine negligible_of_le ?_ (negligible_polynomial_mul hc P)
  intro k
  rw [sq_abs]
  refine (ENNReal.ofReal_le_ofReal (adaptive (narrow k) (hh k) (cutoff k)
    (High.observer Slot.full D k) (J k))).trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  have he : P.eval k = (dimension k+1)*4 := by
    simp [P, dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]
  rw [he]
  exact_mod_cast Nat.mul_le_mul_right 4 (Nat.succ_le_succ (Nat.sub_le (dimension k) (h k)))

theorem circular_iff (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : negligible (fun k ↦ ENNReal.ofReal (expense hh D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |residual D J k|) := by
  rw [Core.circular_iff_block Slot.full D
    (Filter.Eventually.of_forall fun _ ↦ min_le_left _ _) Slot.same hz]
  simp_rw [Tangent.table_eq]
  apply Internal.Shuffle.transfer
  simp_rw [difference]
  exact decay hh D J hc

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Path.Block
