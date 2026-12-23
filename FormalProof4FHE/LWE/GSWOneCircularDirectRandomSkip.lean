import FormalProof4FHE.LWE.GSWOneCircularDirectRandomCondition

/-! # Skipping the pinned groups on an original transcript -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame.Shared.Random
open GSWSampling GSWSelfKey Prediction Restriction Interaction Extrapolate BinaryGuessCheck

variable {n d : ℕ} (h : d ≤ n) (S : Groups d) {q : ℕ} [NeZero q]
  (g : GSWGadget.Parameters q) (p : ℕ) (D : Observer g n p)
  (χ : ProbComp (ZMod q)) (R rounds : ℕ)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)
local notation "U" => UniformInterval.draw q R
local notation "W" => UniformInterval.sample q R rounds

def skip (r : Tape n) : Tape n :=
  fun v i ↦ if v ∈ S.map (Fin.castLEEmb h) ∧ i ≠ v then false else r v i

theorem skip_force (r : Tape n) (v : Fin n) (b : Bool) :
    skip h S (force v b r) = force v b (skip h S r) := by
  funext u i
  simp only [skip, force]
  split_ifs <;> grind

theorem commute_fix (s : Bits n) (r : Tape n) :
    fixSet h s S (reindex s r) = reindex s (fixSet h s S r) := by
  funext v i
  by_cases hi : i = v <;> simp [fixSet, reindex, Parity.flipBy, Parity.combine, hi]

theorem skip_target (s : Bits n) (j : ℕ) (r : Tape n) :
    target g p j (skip h S r) s = target g p j (fixSet h s S r) s := by
  funext c
  cases ho : owner g p c with
  | none => simp [target, ho]
  | some v =>
    simp only [target, ho]
    by_cases hv : v ∈ S.map (Fin.castLEEmb h)
    · have ha : active j (skip h S r) v = ∅ := by
        ext i
        by_cases hi : i = v <;> simp [active, skip, hi, hv]
      have ht : (enlarge (active j (skip h S r) v) v s (skip h S r v v)).card ≤ 1 := by
        unfold enlarge
        split <;> simp [ha]
      rw [singleton_signal g p s _ ht, enlarge, ite_eq_left (by simp [fixSet, hv])]
      exact (clean g p s c v ho _ (outside _ _ _)).symm
    · simp [active, skip, fixSet, hv]

noncomputable def scoreAt (s : Bits n) (j : ℕ) :=
  𝔼 r, score (Twin.fixed χ M s) (view g p j (skip h S r) D s)

theorem start (s : Bits n) :
    scoreAt h S g p D χ s 0 = score (Twin.fixed χ M s) (observe g p D s ∅) := by
  rw [scoreAt]
  refine Eq.trans ?_ (Finset.expect_const (s := Finset.univ (α := Tape n)) Finset.univ_nonempty _)
  refine Finset.expect_congr rfl fun r _ ↦ ?_
  apply congrArg (score (Twin.fixed χ M s))
  funext X
  have he : target g p 0 (skip h S r) s = signal g p s ∅ := by
    funext c
    cases ho : owner g p c with
    | none => simp [target, ho]
    | some v =>
      have ht : (enlarge (active 0 (skip h S r) v) v s (skip h S r v v)).card ≤ 1 := by
        unfold enlarge
        split <;> simp [active]
      simp [target, ho, singleton_signal g p s _ ht]
  simp only [view, he, observe]

theorem finish (s : Bits n) :
    residual h g p D χ S s =
      scoreAt h S g p D χ s d - score (Twin.fixed χ M s) (liftObserver g n p D) := by
  unfold residual responseAt scoreAt
  rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
  apply congrArg (· - score (Twin.fixed χ M s) (liftObserver g n p D))
  symm
  refine Fintype.expect_equiv (reindex s) _ _ fun r ↦ ?_
  have he : view g p n (pin d s (fixSet h s S r)) D s = view g p d (skip h S r) D s := by
    funext X
    simp only [view, pinned, skip_target]
  unfold score
  rw [commute_fix, commute, probOutput_congr rfl (simulated g p χ D s _), he]

def attempt (v : Fin n) (b : Bool) :=
  Color.mix fun r : Tape n ↦ test g p (v.val+1) (skip h S (force v b r)) D

def guess (v : Fin n) (X : Raw) :=
  signedChoice (attempt h S g p D v true X) (attempt h S g p D v false X)

noncomputable def success (s : Bits n) (v : Fin n) :=
  (Pr[= s v | key g p χ s >>= guess h S g p D v]).toReal

theorem attempt_eq (s : Bits n) (v : Fin n) (b : Bool) :
    score (key g p U s) (attempt h S g p D v b) =
      𝔼 r, score (Twin.fixed U M s) (view g p (v.val+1) (skip h S (force v b r)) D s) := by
  rw [attempt, Square.mix_score]
  refine Finset.expect_congr rfl fun r _ ↦ ?_
  unfold score
  rw [← probOutput_congr rfl (law g p (v.val+1) (skip h S (force v b r)) R D s)]
  simp only [key, experiment, Twin.fixed, rows, bind_assoc, pure_bind]

set_option maxHeartbeats 800000 in
theorem step (s : Bits n) (v : Fin n) :
    success h S g p D U s v - 1/2 =
      scoreAt h S g p D U s v.val - scoreAt h S g p D U s (v.val+1) := by
  have hc : score (key g p U s) (attempt h S g p D v (s v)) = scoreAt h S g p D U s v.val := by
    rw [attempt_eq, scoreAt]
    refine Finset.expect_congr rfl fun r _ ↦ ?_
    apply congrArg (score (Twin.fixed U M s))
    funext X
    simp only [view, skip_force, correct]
  have ha : score (key g p U s) (attempt h S g p D v true) +
      score (key g p U s) (attempt h S g p D v false) = 2 * scoreAt h S g p D U s (v.val+1) := by
    rw [attempt_eq, attempt_eq]
    exact average v (fun r ↦ score (Twin.fixed U M s) (view g p (v.val+1) (skip h S r) D s))
  have he : (Pr[= true | key g p U s >>= guess h S g p D v]).toReal =
      (score (key g p U s) (attempt h S g p D v true) + 1 -
        score (key g p U s) (attempt h S g p D v false)) / 2 := by
    unfold guess score
    rw [probOutput_congr rfl (evalDist_bind_signedChoice _ _ _), probOutput_true_signedChoice]
  unfold success
  cases h : s v
  · rw [h] at hc
    rw [probOutput_false_eq_sub, probFailure_eq_zero, tsub_zero,
      ENNReal.toReal_sub_of_le probOutput_le_one ENNReal.one_ne_top, ENNReal.toReal_one, he]
    linarith
  · rw [h] at hc
    rw [he]
    linarith



end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame.Shared.Random
