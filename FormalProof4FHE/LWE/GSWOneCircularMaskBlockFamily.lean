import FormalProof4FHE.LWE.GSWOneCircularMaskBlockRank

/-! # One d-dimensional narrow LWE test and an n-dimensional statistical bound -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Block
open Restriction Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
  Tangent.Clique

variable {d : ℕ → ℕ}
  (e : ∀ k, Fin (d k) ⊕ Fin (dimension k - d k) ≃ Fin (dimension k))
  (D : ∀ k, ViewObserver k)

def challenge (k : ℕ) :=
  NoiseFlooding.reduction (fresh k) (test (e k) (native k) (publicSamples k) (D k))

noncomputable def expense (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (d k) (count k) (narrow k)) (challenge e D k)

noncomputable def remaining (k : ℕ) :=
  𝔼 A, Shear.sample (native k) (publicSamples k) A
    (row (e k) (native k) (publicSamples k) (fresh k) (D k) A).val

noncomputable def weight (k : ℕ) :=
  (rank (e k) (native k) (publicSamples k) (fresh k) (D k) : ℝ) *
    variance (e k) (native k) (publicSamples k) (fresh k) (D k)

theorem weight_le (k : ℕ) : weight e D k ≤ (Shear.changeRank D k : ℝ) := by
  refine (mul_le_of_le_one_right (Nat.cast_nonneg _) (variance_le (e k) (native k)
    (publicSamples k) (fresh k) (D k))).trans ?_
  exact Nat.cast_le.mpr (rank_le (e k) (native k) (publicSamples k) (fresh k) (D k))

theorem circular_iff (hc : negligible (fun k ↦ ENNReal.ofReal (expense e D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remaining e D k|) := by
  have hw := Restriction.wide_negligible (r := d)
    (fun k ↦ test (e k) (native k) (publicSamples k) (D k)) hc
  simp_rw [← Direct.origin]
  apply Internal.Shuffle.transfer
  refine negligible_of_le ?_ (negligible_ofReal_add hw hw)
  intro k
  apply ENNReal.ofReal_le_ofReal
  rw [remaining, ← identity, sub_sub_cancel, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    two_mul, advantage_eq_boolDistAdvantage]
  exact le_rfl

theorem of_weight (hc : negligible (fun k ↦ ENNReal.ofReal (expense e D k)))
    (hw : negligible (fun k ↦ ENNReal.ofReal (weight e D k / 2^(dimension k)))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  rw [circular_iff e D hc]
  apply Tangent.Joint.decay
  refine negligible_of_le ?_ hw
  intro k
  rw [sq_abs, remaining, ← identity]
  exact ENNReal.ofReal_le_ofReal (weighted (e k) (native k) (publicSamples k) (fresh k) (D k))

theorem of_rank (hc : negligible (fun k ↦ ENNReal.ofReal (expense e D k)))
    (hr : ∀ᶠ k in Filter.atTop,
      rank (e k) (native k) (publicSamples k) (fresh k) (D k) * 2^k ≤ 2^(dimension k)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  apply of_weight e D hc
  refine negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible
  filter_upwards [hr] with k hk
  apply ENNReal.ofReal_le_ofReal
  unfold weight
  refine (div_le_div_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg _)
    (variance_le _ _ _ _ _)) (by positivity)).trans ?_
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast hk

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Block
