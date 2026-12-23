import FormalProof4FHE.LWE.GSWOneCircularDirectOriginalEarly

/-! # One narrow binary LWE test for a variable prediction cutoff -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {d : ℕ → ℕ} (h : ∀ k, d k ≤ dimension k) (D : ∀ k, ViewObserver k)

def challenge (k : ℕ) := trial (native k) (publicSamples k) (D k) (h k) (d k)

noncomputable def accumulated (k : ℕ) :=
  early (native k) (publicSamples k) (D k) (fresh k) (h k)

noncomputable def cost (k : ℕ) :=
  gap (native k) (publicSamples k) (D k) (fresh k) (h k) (d k)

theorem error_decay :
    negligible (fun k ↦ ENNReal.ofReal
      |response D k ∅ - 2 * cost h D k - accumulated h D k|) := by
  refine negligible_of_le ?_
    (negligible_polynomial_mul DiscreteGaussianTail.half_pow_negligible ((size+2)*rowPolynomial))
  intro k
  rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat, size_eq, rowPolynomial_eval,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_mul (dimension k + 2),
    Nat.cast_add (dimension k) 2, Nat.cast_ofNat, mul_assoc (↑(dimension k) + 2 : ℝ)]
  apply ENNReal.ofReal_le_ofReal
  refine (bounded (native k) (publicSamples k) (D k) (wideRadius k) (retries k) (h k)).trans ?_
  refine mul_le_mul (add_le_add (Nat.cast_le.mpr (h k)) le_rfl) ?_ (by positivity) (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  unfold retries scale
  nlinarith

theorem circular_iff_accumulated
    (hc : negligible (fun k ↦ ENNReal.ofReal (Prefix.narrowCost (challenge h D) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |accumulated h D k|) := by
  simp_rw [← origin]
  apply Internal.Shuffle.transfer
  refine negligible_of_le ?_ (negligible_ofReal_add (error_decay h D)
    (Prefix.twice_negligible (challenge h D) hc))
  intro k
  apply ENNReal.ofReal_le_ofReal
  rw [advantage_eq_boolDistAdvantage]
  change |response D k ∅ - accumulated h D k| ≤
    |response D k ∅ - 2 * cost h D k - accumulated h D k| + 2 * |cost h D k|
  generalize response D k ∅ = a, accumulated h D k = b, cost h D k = c
  have he := abs_add_le (a - 2*c - b) (2*c)
  rwa [show a - 2*c - b + 2*c = a - b by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at he

variable [∀ k, NeZero (d k)]

noncomputable def bias (k : ℕ) :=
  (Pr[= true | game (native k) (publicSamples k) (D k) (fresh k) (h k)]).toReal - 1/2

theorem circular_iff_first
    (hc : negligible (fun k ↦ ENNReal.ofReal (Prefix.narrowCost (challenge h D) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |bias h D k|) := by
  rw [circular_iff_accumulated h D hc]
  have he (k : ℕ) : |accumulated h D k| = (d k:ℝ) * |bias h D k| := by
    rw [accumulated, game_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg (d k) : (0:ℝ) ≤ _)]
    rfl
  constructor
  · intro ha
    refine negligible_of_le ?_ ha
    intro k
    rw [he]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (abs_nonneg _)
      (by exact_mod_cast NeZero.pos (d k)))
  · intro hb
    refine negligible_of_le ?_ (negligible_polynomial_mul hb size)
    intro k
    rw [he, size_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h k))
      (abs_nonneg _))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame
