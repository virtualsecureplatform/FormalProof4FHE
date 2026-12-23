import FormalProof4FHE.LWE.GSWOneCircularMaskProtocol

/-! # Low-rank projection and interactive protocols for the native family -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable (D : ∀ k, ViewObserver k)
  (U : ∀ k, Submodule ℝ (EuclideanSpace ℝ (Fin (count k) → ZMod (modulus k))))

noncomputable def remainder (k : ℕ) :=
  |tail (native k) (publicSamples k) (fresh k) (D k) (U k)|

theorem sqrt_decay (L : ℕ → ℕ)
    (size : ∀ᶠ k in Filter.atTop, L k * 2^k ≤ 2^(dimension k)) :
    negligible (fun k ↦ ENNReal.ofReal (Real.sqrt ((L k : ℝ) / 2^(dimension k)))) := by
  simpa only [Fintype.card_fin] using
    decay (ι := fun k ↦ Fin (L k)) (by simpa only [Fintype.card_fin] using size)

theorem subspace_iff
    (size : ∀ᶠ k in Filter.atTop, Module.finrank ℝ (U k) * 2^k ≤ 2^(dimension k)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (remainder D U k)) := by
  have h (k : ℕ) := abs_le.mp
    (remove_subspace (native k) (publicSamples k) (fresh k) (D k) (U k))
  constructor
  · intro hc
    refine negligible_of_le ?_ (negligible_ofReal_add hc (sqrt_decay _ size))
    intro k
    apply ENNReal.ofReal_le_ofReal
    unfold remainder
    linarith [(h k).1]
  intro hc
  refine negligible_of_le ?_ (negligible_ofReal_add hc (sqrt_decay _ size))
  intro k
  apply ENNReal.ofReal_le_ofReal
  unfold remainder
  linarith [(h k).2]

theorem of_interactive (L : ℕ → ℕ)
    (size : ∀ᶠ k in Filter.atTop, L k * 2^k ≤ 2^(dimension k))
    (tree : ∀ k, Protocol (L k) (response (native k) (publicSamples k) (D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  refine negligible_of_le ?_ (sqrt_decay L size)
  intro k
  apply ENNReal.ofReal_le_ofReal
  exact Real.le_sqrt_of_sq_le (interactive (native k) (publicSamples k) (fresh k)
    (D k) (tree k))

end FormalProof4FHE.LWE.GSWOneCircular.Mask
