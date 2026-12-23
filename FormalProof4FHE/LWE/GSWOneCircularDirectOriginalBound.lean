import FormalProof4FHE.LWE.GSWOneCircularDirectOriginalGuess

/-! # A single full-dimension binary LWE test and clean-key bit prediction -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original
open GSWSampling GSWSelfKey Prediction Restriction Interaction GSWQuadraticPreimageGSW Extrapolate
  BinaryGuessCheck

variable {q n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)

variable (D : Observer g n p) (χ : ProbComp (ZMod q)) (R rounds : ℕ)
local notation "U" => UniformInterval.draw q R
local notation "W" => UniformInterval.sample q R rounds

def challenge := signed 0 (endpoint g p D) (liftObserver g n p D)

noncomputable def lwe :=
  delta (LearningWithErrors.distr (binary n M χ))
    (LearningWithErrors.uniformDistr (binary n M χ)) (challenge g p D)

theorem real_score (K : Raw → ProbComp Bool) :
    score (LearningWithErrors.distr (binary n M χ)) K = 𝔼 s, score (Twin.fixed χ M s) K := by
  have hu : evalDist (LearningWithErrors.distr (binary n M χ) >>= K) = evalDist (do
      let s ← $ᵗ Bits n
      Twin.fixed χ M s >>= K) := by
    simp [LearningWithErrors.distr, binary, embeddedBatchProblem, Twin.fixed, monad_norm]
    rw [evalDist_bind_bind_swap]
  unfold score
  rw [probOutput_congr rfl hu, BlockBinary.probOutput_bind_uniform_fintype_toReal,
    Fintype.expect_eq_sum_div_card]

theorem split_gap :
    curve g p χ D ∅ - 2 * lwe g p D χ =
      𝔼 s, (score (Twin.fixed χ M s) (observe g p D s ∅) -
        score (Twin.fixed χ M s) (endpoint g p D)) := by
  rw [lwe, challenge, delta_signed, delta, delta, real_score, real_score]
  rw [show LearningWithErrors.uniformDistr (binary n M χ) = ($ᵗ Raw) from
    AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _, uniform, curve, Finset.expect_sub_distrib, Finset.expect_sub_distrib]
  ring

noncomputable def bias :=
  𝔼 s, 𝔼 v, (success g p D χ s v - 1/2)

theorem total :
    (n:ℝ) * bias g p D χ = 𝔼 s, ∑ v, (success g p D χ s v - 1/2) := by
  rw [bias, Finset.mul_expect]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  by_cases h : n = 0
  · subst n
    simp
  exact mul_div_cancel₀ _ (by exact_mod_cast h)

theorem exact_gap :
    curve g p U D ∅ - 2 * lwe g p D U = (n:ℝ) * bias g p D U := by
  rw [split_gap, total]
  exact Finset.expect_congr rfl fun s _ ↦ (telescope g p D R s).symm

theorem success_distance (s : Bits n) (v : Fin n) :
    |success g p D W s v - success g p D U s v| ≤ (M:ℝ) * (1/2:ℝ)^rounds := by
  let K := fun X : Raw ↦ guess g p D v (X.1, X.2 + signal g p s ∅)
  have h := score_distance R rounds s K
  unfold success key
  simp only [bind_assoc, pure_bind]
  cases hbit : s v
  · rw [probOutput_false_eq_sub, probFailure_eq_zero, tsub_zero,
      ENNReal.toReal_sub_of_le probOutput_le_one ENNReal.one_ne_top,
      probOutput_false_eq_sub, probFailure_eq_zero, tsub_zero,
      ENNReal.toReal_sub_of_le probOutput_le_one ENNReal.one_ne_top,
      sub_sub_sub_cancel_left, abs_sub_comm]
    exact h
  · exact h

theorem bounded_gap :
    |curve g p W D ∅ - 2 * lwe g p D W - (n:ℝ) * bias g p D W| ≤
      ((n:ℝ)+2) * ((M:ℝ) * (1/2:ℝ)^rounds) := by
  rw [split_gap, total, ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_)
  have h₁ := score_distance R rounds s (observe g p D s ∅)
  have h₂ := score_distance R rounds s (endpoint g p D)
  have h₃ := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
    (Finset.sum_le_sum (fun v _ ↦ success_distance g p D R rounds s v))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_sub_distrib] at h₃
  have he := telescope g p D R s
  rw [Finset.sum_sub_distrib] at he ⊢
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith

theorem reduction :
    advantage g n p W D ≤ 2 * |lwe g p D W| + (n:ℝ) * |bias g p D W| +
      ((n:ℝ)+2) * ((M:ℝ) * (1/2:ℝ)^rounds) := by
  rw [← origin]
  have h := bounded_gap g p D R rounds
  generalize curve g p W D ∅ = a, lwe g p D W = b, bias g p D W = c at *
  have hb := abs_le.mp (le_refl |b|)
  have hc := mul_le_mul_of_nonneg_left (abs_le.mp (le_refl |c|)).1 (Nat.cast_nonneg (α := ℝ) n)
  have hd := mul_le_mul_of_nonneg_left (le_abs_self c) (Nat.cast_nonneg (α := ℝ) n)
  rw [abs_le] at h ⊢
  constructor <;> linarith

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original
