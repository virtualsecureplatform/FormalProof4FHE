import FormalProof4FHE.LWE.GSWOneCircularDirectOriginalMoment

/-! # One binary LWE test controlling the second moment at the cutoff -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame.Shared
open GSWSampling GSWSelfKey Prediction Restriction Interaction GSWQuadraticPreimageGSW Extrapolate
  BinaryGuessCheck

variable {q n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)

variable (D : Observer g n p) (χ : ProbComp (ZMod q)) {d : ℕ} (h : d ≤ n)
local notation "L" => LearningWithErrors.distr (binary d (M+M) χ)
local notation "I" => LearningWithErrors.uniformDistr (binary d (M+M) χ)

def pair (r : Tape n) := Twin.check (signed 0 (move g p D r) (liftObserver g n p D))

def check (j : ℕ) (s : Bits n) :=
  Color.mix fun r ↦ pair g p D (pin j s r)

def double := Prefix.pad h (check g p D d)

theorem conditional (s : Bits n) (r : Tape n) :
    score (Twin.fixed χ (M+M) s) (pair g p D r) =
      1/2 + (responseAt g p D χ s r)^2 / 16 := by
  have hu : score ($ᵗ Raw) (move g p D r) = score ($ᵗ Raw) (liftObserver g n p D) := by
    let E := Equiv.subRight (patch g p r)
    unfold score
    rw [probOutput_congr rfl (show evalDist (($ᵗ Raw) >>= move g p D r) =
      evalDist (($ᵗ Raw) >>= liftObserver g n p D) from
        evalDist_bind_bijective_uniform_cross E E.bijective _)]
  rw [pair, Square.check_real, delta_signed, delta, delta, hu, responseAt]
  ring

theorem identity :
    delta L I (double g p D h) = energy g p D χ d / 16 := by
  have hr := Prefix.real_law h χ (check g p D d) (by
    intro a b
    have hp (r : Tape n) : pin d (join (Prefix.splitAt h) Bool (a,b)) r =
        pin d (join (Prefix.splitAt h) Bool (fun _ ↦ false,b)) r := by
      funext v i
      unfold pin
      split
      · next hi =>
          have hm := congrFun (Prefix.mix_eq h a b (r v) d le_rfl) v
          simpa only [mix, ite_eq_right (Nat.not_lt.mpr hi.2)] using hm
      · rfl
    unfold check
    simp_rw [hp])
  have hu := Prefix.uniform_law h χ (check g p D d)
  have he : evalDist (Pair.instanceDraw n (M+M) χ >>= fun x ↦ check g p D d x.1 x.2) =
      evalDist (do
        let s ← $ᵗ Bits n
        Twin.fixed χ (M+M) s >>= check g p D d s) := by
    simp only [Pair.instanceDraw, Twin.fixed, bind_assoc, pure_bind]
  unfold LearningWithErrors.realExperiment at hr
  unfold LearningWithErrors.randomExperiment at hu
  unfold double delta score
  rw [probOutput_congr rfl (hr.trans he), probOutput_congr rfl hu,
    BlockBinary.probOutput_bind_uniform_fintype_toReal,
    BlockBinary.probOutput_bind_uniform_fintype_toReal]
  change (∑ s, score (Twin.fixed χ (M+M) s) (check g p D d s)) / _ -
    (∑ b : Bits (n-d), score ($ᵗ BatchTranscript (ZMod q) n (M+M))
      (check g p D d (join (Prefix.splitAt h) Bool (fun _ ↦ false,b)))) / _ = _
  rw [← Fintype.expect_eq_sum_div_card, ← Fintype.expect_eq_sum_div_card]
  have hz (s : Bits n) : score ($ᵗ BatchTranscript (ZMod q) n (M+M))
      (check g p D d s) = 1/2 := by
    rw [check, Square.mix_score]
    simp only [pair, Square.check_uniform, Finset.expect_const Finset.univ_nonempty]
  have hs (s : Bits n) : score (Twin.fixed χ (M+M) s) (check g p D d s) =
      1/2 + moment s (responseAt g p D χ s) d / 16 := by
    rw [check, Square.mix_score, moment]
    simp_rw [conditional, div_eq_mul_inv]
    rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty, Finset.expect_mul]
  simp_rw [hz, hs]
  rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
    Finset.expect_const Finset.univ_nonempty, add_sub_cancel_left, energy]
  simp_rw [div_eq_mul_inv, Finset.expect_mul]

theorem bound :
    energy g p D χ d = 16 *
      LearningWithErrors.realAdvantage (binary d (M+M) χ) (double g p D h) := by
  rw [advantage_eq_boolDistAdvantage]
  change _ = 16 * |delta L I (double g p D h)|
  have hn : 0 ≤ energy g p D χ d :=
    Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  rw [identity, abs_of_nonneg (by positivity)]
  ring

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame.Shared
