import FormalProof4FHE.LWE.GSWOneCircularCornerIndependent

/-! # A doubled binary LWE batch counts all successful shared guesses -/

open OracleComp
open scoped FormalProof4FHE BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Corner
open GSWSampling Restriction Prediction Interaction Extrapolate Tangent
open Tangent.Clique (guessAt)
open Tangent.Clique.Direct.Square (mix_score check_real check_uniform)

variable {q d n l : ℕ} [NeZero q] (I : List (Triangle.Index d))
  (e : Fin d ⊕ Fin l ≃ Fin n) (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) d (errorCount g n p)
local notation "Double" => BatchTranscript (ZMod q) d (M+M)
local notation "L" => LearningWithErrors.distr (binary d (M+M) χ)
local notation "U" => LearningWithErrors.uniformDistr (binary d (M+M) χ)

def graphTest := Color.mix (fun y ↦ Twin.check (offer I e g p D y))

noncomputable def power (s : Bits d) (S : Groups d) :=
  (delta (Twin.fixed χ M s) ($ᵗ Raw) (offer I e g p D (guessAt s S)))^2

theorem graph_delta :
    4 * delta L U (graphTest I e g p D) = 𝔼 s, 𝔼 S, power I e g p χ D s S := by
  have hr : evalDist (L >>= graphTest I e g p D) =
      evalDist (do
        let s ← $ᵗ Bits d
        Twin.fixed χ (M+M) s >>= graphTest I e g p D) := by
    simp only [LearningWithErrors.distr, binary, embeddedBatchProblem, Twin.fixed,
      bind_assoc, pure_bind]
    rw [evalDist_bind_bind_swap]
  have hu : score U (graphTest I e g p D) = 1/2 := by
    rw [show U = ($ᵗ Double) from AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _,
      graphTest, mix_score]
    simp only [check_uniform, Finset.expect_const Finset.univ_nonempty]
  rw [delta, hu]
  have hh : score L (graphTest I e g p D) =
      𝔼 s, score (Twin.fixed χ (M+M) s) (graphTest I e g p D) := by
    unfold score
    rw [probOutput_congr rfl hr, BlockBinary.probOutput_bind_uniform_fintype_toReal,
      Fintype.expect_eq_sum_div_card]
  rw [hh, ← Finset.expect_const (s := Finset.univ) (ι := Bits d) Finset.univ_nonempty
    (1/2 : ℝ), ← Finset.expect_sub_distrib, Finset.mul_expect]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [graphTest, mix_score, ← Finset.expect_const (s := Finset.univ) (ι := Bits d)
    Finset.univ_nonempty (1/2 : ℝ), ← Finset.expect_sub_distrib, Finset.mul_expect]
  symm
  refine Fintype.expect_equiv (guessAt s) _ _ fun S ↦ ?_
  rw [check_real, power]
  ring

theorem count_bound (A : Finset (Groups d)) (ha : ∀ S ∈ A, Free I S) :
    (A.card : ℝ) * ((perturbed (keep q I) e g p χ D).boolDistAdvantage
      (ideal g n p >>= D))^2 ≤ 4 * 2^d *
        LearningWithErrors.realAdvantage (binary d (M+M) χ) (graphTest I e g p D) := by
  have h (s : Bits d) : (A.card : ℝ) * (bias I e g p χ D s)^2 ≤
      2^d * (𝔼 S, power I e g p χ D s S) := by
    have hc : (Fintype.card (Groups d) : ℝ) = 2^d := by simp [Groups]
    rw [Fintype.expect_eq_sum_div_card, hc, mul_div_cancel₀ _ (by positivity)]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun _ _ _ ↦ sq_nonneg _))
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact le_of_eq (Finset.sum_congr rfl fun S hs ↦ by
      rw [power, good_delta I e g p χ D s S (ha S hs)])
  have hb := Finset.expect_le_expect (s := Finset.univ) (fun s _ ↦ h s)
  rw [← Finset.mul_expect, ← Finset.mul_expect, ← graph_delta] at hb
  rw [advantage_eq_boolDistAdvantage]
  change _ ≤ 4 * 2^d * |delta L U (graphTest I e g p D)|
  refine (mul_le_mul_of_nonneg_left (square_bound I e g p χ D) (by positivity)).trans
    (hb.trans ?_)
  rw [← mul_assoc, mul_comm _ (4:ℝ)]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)

end FormalProof4FHE.LWE.GSWOneCircular.Corner
