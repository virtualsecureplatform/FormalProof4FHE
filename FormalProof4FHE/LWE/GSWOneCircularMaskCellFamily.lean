import FormalProof4FHE.LWE.GSWOneCircularMaskCellLayer

/-! # The residual single-entry comparison for the original stored key -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate
  GSWStoredSecurityView GSWMixedStoredView

variable {q n : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (g : GSWGadget.Parameters q)
  (p : ℕ) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)
local notation "Coins" => Fin (errorCount g n p) → ZMod q
local notation "J" => jointLayout g n p

variable [NeZero (errorCount g n p)]

def observer := Color.mix (stage (averaged g p D))

noncomputable def bias :=
  delta (real g n p χ) (one (n := n) χ g p) (observer g p D)

theorem reduction :
    delta (real g n p χ) (zero g n p χ) D - (M:ℝ)^2 * bias χ g p D =
      2 * delta (LearningWithErrors.distr (binary n M χ))
        (LearningWithErrors.uniformDistr (binary n M χ)) (challenge g p D) := by
  rw [bias, observer, telescope _ _ _ _ (single_gap χ g p D), origin, ← endpoint_gap, delta]
  ring

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

local instance count_ne (k : ℕ) : NeZero (count k) :=
  ⟨by unfold count errorCount publicSamples; omega⟩

variable (A : ∀ k, ViewObserver k)

def tester (k : ℕ) := challenge (native k) (publicSamples k) (A k)

noncomputable def single (k : ℕ) :=
  bias (fresh k) (native k) (publicSamples k) (A k)

theorem circular_iff_single
    (hc : negligible (fun k ↦ ENNReal.ofReal (Prefix.narrowCost (d := dimension) (tester A) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (A k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |single A k|) := by
  let x := fun k ↦ delta (real (native k) (dimension k) (publicSamples k) (fresh k))
    (zero (native k) (dimension k) (publicSamples k) (fresh k)) (A k)
  let y := fun k ↦ (count k:ℝ)^2 * single A k
  have he : negligible (fun k ↦ ENNReal.ofReal |x k - y k|) := by
    refine negligible_of_le ?_ (Prefix.twice_negligible (d := dimension) (tester A) hc)
    intro k
    apply ENNReal.ofReal_le_ofReal
    dsimp only [x, y, single, count]
    rw [reduction, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), advantage_eq_boolDistAdvantage]
    exact le_rfl
  change negligible (fun k ↦ ENNReal.ofReal |x k|) ↔ _
  rw [Internal.Shuffle.transfer x y he]
  simp only [y, abs_mul, abs_pow, Nat.abs_cast]
  constructor
  · intro ha
    refine negligible_of_le ?_ ha
    intro k
    apply ENNReal.ofReal_le_ofReal
    apply le_mul_of_one_le_left (abs_nonneg _)
    have hn : (1:ℝ) ≤ count k := by exact_mod_cast NeZero.pos (count k)
    nlinarith
  · intro hb
    refine negligible_of_le ?_ (negligible_polynomial_mul hb (rowPolynomial^2))
    intro k
    rw [Polynomial.eval_pow, rowPolynomial_eval, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell
