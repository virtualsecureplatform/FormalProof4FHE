import FormalProof4FHE.LWE.GSWOneCircularReorderUpper

/-! # Removing all message interactions of order at most k in the genuine key -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Extrapolate BinaryGuessCheck
open Matrix Recycle Restriction GSWSelfKey GSWSampling Prediction GSWStoredSecurityView
  GSWMixedStoredView GSWQuadraticPreimage Direct.Complement

open Interaction

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

noncomputable def table (k : ℕ) (D : ViewObserver k) (y s : Bits (dimension k))
    (S : Groups (dimension k)) :=
  effect (fresh k) (native k) (publicSamples k) D s (Interaction.replace S s y)

noncomputable def upper (k : ℕ) (D : ViewObserver k) (y s : Bits (dimension k)) :=
  upperPart (cubic k) (k+1) (table k D y s)

theorem room (k : ℕ) : cubic k * (k+1)^2 ≤ dimension k := by
  rw [← Flip.Original.size_eq]
  simp only [Flip.Original.size, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    cubic, ← pow_add]
  exact Nat.le_mul_of_pos_left _ (by decide)

theorem uniform_columns (P : Polynomial ℕ) (hl : Hard cubic) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k (D : ViewObserver k), Within P k D → ∀ (y : Bits (dimension k))
        (S : Groups (dimension k)), cubic k ≤ S.card → (𝔼 s, |table k D y s S|) ≤ ε k := by
  obtain ⟨b,hb,hu⟩ := uniform_cost P hl
  refine ⟨fun k ↦ Real.sqrt (4 * b k),?_,?_⟩
  · refine SearchFiber.decay_of_square _ (fun _ ↦ Real.sqrt_nonneg _) ?_
    refine negligible_of_le ?_ (negligible_polynomial_mul hb 4)
    intro k
    by_cases h : 0 ≤ 4 * b k
    · rw [Real.sq_sqrt h, Polynomial.eval_ofNat, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _),Nat.cast_ofNat]
    · simp [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)]
  intro k D hd y S hs
  apply Real.le_sqrt_of_sq_le
  refine (mean_square _).trans ?_
  simp only [sq_abs]
  exact exterior_bound (native k) (publicSamples k) D (Interaction.layout hs)
    (fresh k) (fun s ↦ Interaction.replace S s y)
    (fun a b ↦ Interaction.independent hs a b y) (b k) (hu k D hd _)

theorem uniform_upper (P : Polynomial ℕ) (hl : Hard cubic) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k (D : ViewObserver k), Within P k D → ∀ y : Bits (dimension k),
        (𝔼 s, |table k D y s ∅ - upper k D y s|) ≤ ε k := by
  obtain ⟨b,hb,hu⟩ := uniform_columns P hl
  refine ⟨fun k ↦ 2 * ((k+1 : ℕ) : ℝ) * b k,?_,
    fun k D hd y ↦ upper_l1 (table k D y) (room k) _ (hu k D hd y)⟩
  refine negligible_of_le ?_ (negligible_polynomial_mul hb (2 * (Polynomial.X + 1)))
  intro k
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_one,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),Nat.cast_mul,Nat.cast_ofNat]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
