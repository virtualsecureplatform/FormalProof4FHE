import FormalProof4FHE.LWE.GSWOneCircularDirectOriginalStored

/-! # Simulating a partially randomized key with a smaller LWE dimension -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame
open GSWSampling GSWSelfKey Prediction Restriction Interaction GSWQuadraticPreimageGSW Extrapolate
  BinaryGuessCheck

variable {q n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)

def pin (j : ℕ) (s : Bits n) (r : Tape n) : Tape n :=
  fun v i ↦ if i = v ∧ j ≤ v.val then s v else r v i

theorem commute (j : ℕ) (s : Bits n) (r : Tape n) :
    pin j s (reindex s r) = reindex s (pin j s r) := by
  funext v i
  by_cases h : i = v <;> simp [pin, reindex, Parity.flipBy, Parity.combine, h]

theorem pinned (j : ℕ) (s : Bits n) (r : Tape n) :
    target g p n (pin j s r) s = target g p j r s := by
  funext c
  cases h : owner g p c with
  | none => simp [target, h]
  | some v =>
    simp only [target, h]
    by_cases hv : j ≤ v.val
    · have ha : active j r v = ∅ := by simp [active, Nat.not_lt.mpr hv]
      have ht : (enlarge (active j r v) v s (r v v)).card ≤ 1 := by
        unfold enlarge
        split <;> simp [ha]
      rw [singleton_signal g p s _ ht, enlarge, ite_eq_left (by simp [pin, hv])]
      exact clean g p s c v h _ (outside _ _ _)
    · simp [active, pin, hv, Nat.lt_of_not_ge hv, v.isLt]

variable (D : Observer g n p) (χ : ProbComp (ZMod q))
  {d : ℕ} (h : d ≤ n)

def partialTest (j : ℕ) (s : Bits n) :=
  Color.mix fun r ↦ move g p D (pin j s r)

theorem independent (j : ℕ) (hj : d ≤ j) (a : Bits d) (b : Bits (n-d)) :
    partialTest g p D j (join (Prefix.splitAt h) Bool (a,b)) =
      partialTest g p D j (join (Prefix.splitAt h) Bool (fun _ ↦ false,b)) := by
  have he (r : Tape n) : pin j (join (Prefix.splitAt h) Bool (a,b)) r =
      pin j (join (Prefix.splitAt h) Bool (fun _ ↦ false,b)) r := by
    funext v i
    unfold pin
    split
    · next hi =>
        have hm := congrFun (Prefix.mix_eq h a b (r v) j hj) v
        simpa only [mix, ite_eq_right (Nat.not_lt.mpr hi.2)] using hm
    · rfl
  unfold partialTest
  simp_rw [he]

theorem score_eq (j : ℕ) (s : Bits n) :
    score (Twin.fixed χ M s) (partialTest g p D j s) = stage g p χ D s j := by
  rw [partialTest, Square.mix_score, stage]
  symm
  refine Fintype.expect_equiv (reindex s) _ _ fun r ↦ ?_
  have he : view g p n (pin j s r) D s = view g p j r D s := by
    funext X
    simp only [view, pinned]
  unfold score
  rw [commute, probOutput_congr rfl (simulated g p χ D s (pin j s r)), he]

theorem null (j : ℕ) (s : Bits n) :
    score ($ᵗ Raw) (partialTest g p D j s) = score ($ᵗ Raw) (liftObserver g n p D) := by
  rw [partialTest, Square.mix_score]
  refine Eq.trans ?_ (Finset.expect_const (s := Finset.univ (α := Tape n)) Finset.univ_nonempty _)
  refine Finset.expect_congr rfl fun r _ ↦ ?_
  let E := Equiv.subRight (patch g p (pin j s r))
  unfold score
  rw [probOutput_congr rfl (show evalDist (($ᵗ Raw) >>= move g p D (pin j s r)) =
    evalDist (($ᵗ Raw) >>= liftObserver g n p D) from
      evalDist_bind_bijective_uniform_cross E E.bijective _)]

def control (j : ℕ) (s : Bits n) :=
  signed 0 (partialTest g p D j s) (liftObserver g n p D)

def trial (j : ℕ) := Prefix.pad h (control g p D j)

noncomputable def gap (j : ℕ) :=
  delta (LearningWithErrors.distr (binary d M χ))
    (LearningWithErrors.uniformDistr (binary d M χ)) (trial g p D h j)

theorem identity (j : ℕ) (hj : d ≤ j) :
    2 * gap g p D χ h j = 𝔼 s, (stage g p χ D s j -
      score (Twin.fixed χ M s) (liftObserver g n p D)) := by
  have hr := Prefix.real_law h χ (control g p D j) (by
    intro a b
    rw [control, control, independent g p D h j hj])
  have hu := Prefix.uniform_law h χ (control g p D j)
  have he : evalDist (Pair.instanceDraw n M χ >>= fun x ↦ control g p D j x.1 x.2) =
      evalDist (do
        let s ← $ᵗ Bits n
        Twin.fixed χ M s >>= control g p D j s) := by
    simp only [Pair.instanceDraw, Twin.fixed, bind_assoc, pure_bind]
  unfold LearningWithErrors.realExperiment at hr
  unfold LearningWithErrors.randomExperiment at hu
  unfold gap trial delta score
  rw [probOutput_congr rfl (hr.trans he), probOutput_congr rfl hu,
    BlockBinary.probOutput_bind_uniform_fintype_toReal,
    BlockBinary.probOutput_bind_uniform_fintype_toReal]
  change 2 * ((∑ s, score (Twin.fixed χ M s) (control g p D j s)) / _ -
    (∑ b : Bits (n-d), score ($ᵗ Raw)
      (control g p D j (join (Prefix.splitAt h) Bool (fun _ ↦ false,b)))) / _) = _
  rw [← Fintype.expect_eq_sum_div_card, ← Fintype.expect_eq_sum_div_card]
  have hs (P : ProbComp Raw) (s : Bits n) :
      score P (control g p D j s) =
        (score P (partialTest g p D j s) + 1 - score P (liftObserver g n p D)) / 2 := by
    unfold control signed score
    simp only [Nat.zero_mod, ite_true]
    rw [probOutput_congr rfl (evalDist_bind_signedChoice _ _ _), probOutput_true_signedChoice]
  have hz (s : Bits n) : score ($ᵗ Raw) (control g p D j s) = 1/2 := by
    rw [hs, null]; ring
  simp_rw [hz, Finset.expect_const Finset.univ_nonempty, hs, score_eq]
  rw [← Finset.expect_const (s := Finset.univ (α := Bits n)) Finset.univ_nonempty (1/2 : ℝ),
    ← Finset.expect_sub_distrib, Finset.mul_expect]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  unfold score
  ring

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame
