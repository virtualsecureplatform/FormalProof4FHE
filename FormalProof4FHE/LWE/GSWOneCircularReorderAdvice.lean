import FormalProof4FHE.LWE.GSWOneCircularReorderFixCoins

/-! # Narrow binary LWE with polynomial advice and at most two observer calls -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed
open Extrapolate BinaryGuessCheck
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Prediction

abbrev Part (k : ℕ) := BatchTranscript (ZMod (modulus k)) (dimension k) (count k)
abbrev Advice (k : ℕ) := Part k × Part k

noncomputable def lengthPoly : Polynomial ℕ :=
  2 * (Flip.Original.size + 1) * rowPolynomial * (Polynomial.X + 1)^2

theorem size (k : ℕ) : Fintype.card (Advice k) = 2 ^ lengthPoly.eval k := by
  have he : Fintype.card (Matrix (Fin (dimension k)) (Fin (count k)) (ZMod (modulus k))) =
      (modulus k ^ count k) ^ dimension k := by
    rw [Fintype.card_congr Matrix.of.symm]
    simp [ZMod.card]
  simp only [Advice,Part,BatchTranscript,Fintype.card_prod,he,Fintype.card_fun,
    Fintype.card_fin,ZMod.card,lengthPoly,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_one,
    Flip.Original.size_eq,rowPolynomial_eval]
  have ha (x n m : ℕ) : ((2^x)^m)^n * (2^x)^m * (((2^x)^m)^n * (2^x)^m) =
      2 ^ (2 * (n+1) * m * x) := by
    simp only [← pow_mul,← pow_add]
    congr 1
    ring
  have hq : modulus k = 2 ^ (scale k ^ 2) := by unfold modulus; rfl
  simp only [hq]
  exact ha (scale k ^ 2) (dimension k) (count k)

variable {d : ℕ → ℕ} (h : ∀ k, d k ≤ dimension k) (D : ∀ k, ViewObserver k)

noncomputable def expense (k : ℕ) (z : Advice k) :=
  LearningWithErrors.realAdvantage (binary (d k) (count k + count k) (narrow k))
    (test (native k) (publicSamples k) (D k) (Prefix.splitAt (h k)) z)

theorem dominates (k : ℕ) : ∃ z : Advice k, 4 * doubleCost h D k ≤ expense h D k z :=
  lwe (native k) (publicSamples k) (D k) (Prefix.splitAt (h k)) (narrow k) (fresh k)

theorem transfer
    (hc : ∀ z : ∀ k, Advice k, negligible (fun k ↦ ENNReal.ofReal (expense h D k (z k)))) :
    negligible (fun k ↦ ENNReal.ofReal (doubleCost h D k)) := by
  choose z hz using dominates h D
  refine negligible_of_le ?_ (hc z)
  intro k
  apply ENNReal.ofReal_le_ofReal
  have hn : 0 ≤ doubleCost h D k := by
    rw [doubleCost,advantage_eq_boolDistAdvantage]
    exact abs_nonneg _
  linarith [hz k]

theorem circular_iff
    (hc : ∀ z : ∀ k, Advice k, negligible (fun k ↦ ENNReal.ofReal (expense h D k (z k)))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |Diagonal.high h D k|) :=
  Diagonal.circular_iff_high h D (transfer h D hc)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed
