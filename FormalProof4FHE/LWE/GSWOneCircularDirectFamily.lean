import FormalProof4FHE.LWE.GSWOneCircularDirectGrid

/-! # Direct comparison for the original stored key under one binary LWE test -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable (D : ∀ k, ViewObserver k)

def challenge (k : ℕ) :=
  test (Interaction.fits k) (scale k) (native k) (publicSamples k) (D k)

noncomputable def response (k : ℕ) :=
  curve (native k) (publicSamples k) (fresh k) (D k)

noncomputable def remainder (k : ℕ) :=
  Grid.transform (response D k) (sourceDimension k) (scale k)

theorem circular_iff_direct
    (hc : negligible (fun k ↦ ENNReal.ofReal (Prefix.narrowCost (challenge D) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remainder D k|) := by
  have hw := Restriction.wide_negligible (r := sourceDimension) (challenge D) hc
  simp_rw [← origin]
  apply Internal.Shuffle.transfer
  let P : Polynomial ℕ := 2 * (2 * (Polynomial.X + 1) + 1)
  refine negligible_of_le ?_ (negligible_polynomial_mul hw P)
  intro k
  have hn := Interaction.size k
  have hp : P.eval k = 2 * (2 * scale k + 1) := by simp [P, scale]
  rw [remainder, response, comparison (Interaction.fits k) _ _ _ _ _ (by omega), hp,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    Nat.cast_mul, Nat.cast_ofNat]
  exact le_rfl

theorem circular_of_prefix
    (hc : negligible (fun k ↦ ENNReal.ofReal (Prefix.narrowCost (challenge D) k)))
    (P : Polynomial ℕ)
    (hp : ∀ᶠ k in Filter.atTop, ∀ m ≤ dimension k / 2 + 1,
      |Grid.prefixSum (response D k) (scale k) m| ≤ ((P.eval k : ℕ) : ℝ) * 2^(scale k / 6)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  rw [circular_iff_direct D hc]
  exact Grid.prefix_decay (response D) P hp

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct
