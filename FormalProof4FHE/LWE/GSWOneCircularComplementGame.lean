import FormalProof4FHE.LWE.GSWOneCircularComplementLaw

/-! # Scoring the public complement experiment on the bounded fresh key -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Complement
open Recycle Restriction GSWSelfKey GSWSampling Prediction Interaction Extrapolate
  GSWStoredSecurityView GSWMixedStoredView

variable {q n d : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (g : GSWGadget.Parameters q)
  (p : ℕ) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)

open Flip.Original.PrefixGame.Shared.Random
variable (R rounds : ℕ)
local notation "U" => UniformInterval.draw q R
local notation "W" => UniformInterval.sample q R rounds

theorem real_score :
    score (real g n p χ) D = 𝔼 s, score (Twin.fixed χ M s) (mark g p D s) := by
  have he : evalDist (real g n p χ >>= D) = evalDist (do
      let s ← $ᵗ Bits n
      Twin.fixed χ M s >>= mark g p D s) := by
    refine (Prediction.initial g p χ D).symm.trans ?_
    have hz (s r : Bits n) : Prediction.mix 0 s r = s := by funext i; simp [Prediction.mix]
    simp only [Prediction.sequence, Prediction.stage, Pair.instanceDraw, Twin.fixed, mark,
      Prediction.view, liftObserver, bind_assoc, pure_bind, hz]
    refine evalDist_bind_congr' _ fun s ↦ ?_
    refine evalDist_bind_congr' _ fun A ↦ ?_
    refine evalDist_bind_congr' _ fun f ↦ ?_
    rw [SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp)]
  unfold score
  rw [probOutput_congr rfl he, BlockBinary.probOutput_bind_uniform_fintype_toReal,
    Fintype.expect_eq_sum_div_card]

theorem zero_score :
    score (zero g n p χ) D = 𝔼 s, score (Twin.fixed χ M s) (liftObserver g n p D) := by
  rw [← Flip.Original.real_score g p χ]
  simp only [score, zero, map_eq_bind_pure_comp, Function.comp_def,
    bind_assoc, pure_bind]
  rfl

noncomputable def publicGap (T : Groups n) :=
  score (real g n p χ) (applyTo g p D T) - score (zero g n p χ) D

theorem transfer (T : Groups n) :
    |publicGap W g p D T - response W g p D T| ≤ 2 * ((M:ℝ) * (1/2:ℝ)^rounds) := by
  rw [publicGap, real_score, zero_score, response, ← Finset.expect_sub_distrib,
    ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_)
  rw [gap, sub_sub_sub_cancel_right, two_mul]
  have he : score (Twin.fixed U M s) (mark g p (applyTo g p D T) s) =
      score (Twin.fixed U M s) (mark g p D (guessAt s T)) := by
    unfold score
    rw [probOutput_congr rfl (law g p D T R s)]
  refine (abs_sub_le _ (score (Twin.fixed U M s) (mark g p (applyTo g p D T) s)) _).trans
    (add_le_add (Flip.score_distance R rounds s _) ?_)
  rw [he, abs_sub_comm]
  exact Flip.score_distance R rounds s _

noncomputable def deviation (d : ℕ) :=
  𝔼 T ∈ layer n (d/2), |publicGap χ g p D T|

noncomputable def norm (d : ℕ) :=
  𝔼 T ∈ layer n (d/2), |response χ g p D T|

variable (h : d ≤ n)

include h in
theorem distance :
    deviation W g p D d ≤ norm W g p D d + 2 * ((M:ℝ) * (1/2:ℝ)^rounds) := by
  have hn := inhabited (show d/2 ≤ n by omega)
  rw [deviation, norm, ← Finset.expect_const hn (2 * ((M:ℝ) * (1/2:ℝ)^rounds)),
    ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun T _ ↦ ?_
  exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans ((abs_abs_sub_abs_le_abs_sub _ _).trans
    (transfer g p D R rounds T))))

theorem norm_bound :
    (norm χ g p D d)^2 ≤
      16 * ((d:ℝ)+1) * LearningWithErrors.realAdvantage (binary d (M+M) χ) (pooled g p D h) := by
  refine le_trans ?_ (middle χ g p D h)
  rw [← layer_expect, norm]
  refine (jensen (show d/2 ≤ n by omega) _).trans (Finset.expect_le_expect fun T _ ↦ ?_)
  rw [sq_abs]
  exact mean_square _

def sample (X : StoredView g n p) :=
  uniformTest (applyTo g p D) (d/2) (show d/2 ≤ n from (Nat.div_le_self d 2).trans h) X

noncomputable def difference :=
  score (real g n p χ) D - score (real g n p χ) (sample g p D h)

theorem sample_score :
    score (real g n p χ) (sample g p D h) - score (zero g n p χ) D =
      𝔼 T ∈ layer n (d/2), publicGap χ g p D T := by
  let t := d/2
  have ht : t ≤ n := by unfold t; omega
  let _ : NeZero (n.choose t) := ⟨(Nat.choose_pos ht).ne'⟩
  have he : sample g p D h = Binomial.sampleAt n t ht
      (fun k ↦ applyTo g p D (Unrank.decode n t k).val) :=
    funext (Unrank.sampler_bind n t ht (applyTo g p D))
  simp only [publicGap, Finset.expect_sub_distrib, Finset.expect_const (inhabited (show d/2 ≤ n from ht))]
  rw [he, Binomial.sampleAt_eq]
  apply congrArg (· - score (zero g n p χ) D)
  have hs := (Equiv.ofBijective _ (Unrank.bijective n t)).sum_comp
    (fun A ↦ score (real g n p χ) (applyTo g p D A.val))
  change (∑ i : Fin (n.choose t), score (real g n p χ)
    (applyTo g p D (Unrank.decode n t i).val)) = _ at hs
  rw [layer_expect, mean]
  change score (real g n p χ) (Color.mix (fun k ↦ applyTo g p D (Unrank.decode n t k).val)) = _
  rw [Square.mix_score, Fintype.expect_eq_sum_div_card, Fintype.card_fin, hs]
  exact congrArg (· / (n.choose t : ℝ)) (Finset.sum_attach (layer n t)
    (fun A ↦ score (real g n p χ) (applyTo g p D A)))

theorem comparison :
    |score (real g n p χ) D - score (zero g n p χ) D - difference χ g p D h| ≤
      deviation χ g p D d := by
  rw [difference, sub_sub_sub_cancel_left, sample_score]
  exact Finset.abs_expect_le _ _

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Complement
