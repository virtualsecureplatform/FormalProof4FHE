import FormalProof4FHE.LWE.GSWOneCircularMaskStored
import FormalProof4FHE.LWE.GSWOneCircularTangentJoint

/-! # Statistical cancellation for the native fresh-key family -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask
open Restriction Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {ι : ℕ → Type} [∀ k, Fintype (ι k)] (D : ∀ k, ViewObserver k)
  (tag : ∀ k, Masks (modulus k) (dimension k) (count k) → ι k)
  (G : ∀ k, ι k → (Fin (count k) → ZMod (modulus k)) → ℝ)

theorem decay (size : ∀ᶠ k in Filter.atTop, Fintype.card (ι k) * 2^k ≤ 2^(dimension k)) :
    negligible (fun k ↦ ENNReal.ofReal
      (Real.sqrt ((Fintype.card (ι k) : ℝ) / 2^(dimension k)))) := by
  apply Tangent.Joint.decay
  refine negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible
  filter_upwards [size] with k hk
  apply ENNReal.ofReal_le_ofReal
  rw [Real.sq_sqrt (by positivity), div_pow, one_pow, div_le_div_iff₀ (by positivity)
    (by positivity), one_mul]
  exact_mod_cast hk

noncomputable def remaining (k : ℕ) :=
  |residual (native k) (publicSamples k) (fresh k) (D k) (tag k) (G k)|

theorem circular_iff
    (size : ∀ᶠ k in Filter.atTop, Fintype.card (ι k) * 2^k ≤ 2^(dimension k))
    (hg : ∀ k i x, G k i x ∈ Set.Icc (0:ℝ) 1) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (remaining D tag G k)) := by
  have h (k : ℕ) := abs_le.mp
    (remove (native k) (publicSamples k) (fresh k) (D k) (tag k) (G k) (hg k))
  constructor
  · intro hc
    refine negligible_of_le ?_ (negligible_ofReal_add hc (decay size))
    intro k
    apply ENNReal.ofReal_le_ofReal
    unfold remaining
    linarith [(h k).1]
  intro hc
  refine negligible_of_le ?_ (negligible_ofReal_add hc (decay size))
  intro k
  apply ENNReal.ofReal_le_ofReal
  unfold remaining
  linarith [(h k).2]

theorem of_compressed
    (size : ∀ᶠ k in Filter.atTop, Fintype.card (ι k) * 2^k ≤ 2^(dimension k))
    (K : ∀ k, ι k → (Fin (count k) → ZMod (modulus k)) → ProbComp Bool)
    (factor : ∀ k A x, liftObserver (native k) (dimension k) (publicSamples k) (D k)
      (A,x) = K k (tag k A) x) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  refine negligible_of_le ?_ (decay size)
  intro k
  apply ENNReal.ofReal_le_ofReal
  exact Real.le_sqrt_of_sq_le (compressed (native k) (publicSamples k) (fresh k)
    (D k) (tag k) (K k) (factor k))

end FormalProof4FHE.LWE.GSWOneCircular.Mask
