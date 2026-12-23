import FormalProof4FHE.LWE.GSWOneCircularComplementSingle

/-! # Reducing circular security to a single hidden control complement -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Complement.Single
open Interaction Extrapolate

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

local instance dim_ne (k : ℕ) : NeZero (dimension k) := ⟨by
  rw [← Flip.Original.size_eq]
  simp [Flip.Original.size]⟩

variable {d : ℕ → ℕ} (h : ∀ k, d k ≤ dimension k) (D : ∀ k, ViewObserver k)

noncomputable def single (d : ℕ → ℕ) (k : ℕ) :=
  bias (fresh k) (native k) (publicSamples k) (D k) (d k)

theorem exact (k : ℕ) :
    |sensitivity h D k| = 2 * (dimension k:ℝ)^2 * |single D d k| := by
  rw [sensitivity, ← reduction _ _ _ _ (h k), abs_mul, abs_of_nonneg (by positivity)]
  rfl

theorem circular_iff_single
    (hc : negligible (fun k ↦ ENNReal.ofReal (doubleCost h D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |single D d k|) := by
  rw [circular_iff_complement h D hc]
  constructor
  · intro ha
    refine negligible_of_le ?_ ha
    intro k
    rw [Single.exact]
    apply ENNReal.ofReal_le_ofReal
    apply le_mul_of_one_le_left (abs_nonneg _)
    have hn : (1:ℝ) ≤ dimension k := by exact_mod_cast NeZero.pos (dimension k)
    nlinarith
  · intro hb
    refine negligible_of_le ?_ (negligible_polynomial_mul hb (2 * Flip.Original.size^2))
    intro k
    rw [Single.exact, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat,
      Flip.Original.size_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      Nat.cast_mul 2, Nat.cast_pow, Nat.cast_ofNat]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Complement.Single
