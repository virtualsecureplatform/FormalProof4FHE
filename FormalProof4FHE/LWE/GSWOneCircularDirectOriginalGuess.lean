import FormalProof4FHE.LWE.GSWOneCircularDirectOriginalEndpoint

/-! # Telescoping through a predictor on the unmodified key -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original
open GSWSampling GSWSelfKey Prediction Restriction Interaction GSWQuadraticPreimageGSW Extrapolate
  BinaryGuessCheck

variable {q n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)

def force (v : Fin n) (b : Bool) (r : Tape n) : Tape n :=
  fun i u ↦ if i = v ∧ u = v then b else r i u

def toggle (v : Fin n) : Equiv.Perm (Tape n) :=
  Function.Involutive.toPerm (f := fun r : Tape n ↦ force v (!(r v v)) r) (by
    intro r
    funext i u
    by_cases h : i = v ∧ u = v
    · obtain ⟨rfl,rfl⟩ := h
      simp [force]
    · simp [force, h])

theorem average (v : Fin n) (f : Tape n → ℝ) :
    (𝔼 r, f (force v true r)) + (𝔼 r, f (force v false r)) = 2 * 𝔼 r, f r := by
  rw [two_mul]
  have he : (𝔼 r, f (toggle v r)) = 𝔼 r, f r :=
    Fintype.expect_equiv (toggle v) _ _ (fun _ ↦ rfl)
  conv_rhs => rhs; rw [← he]
  rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun r _ ↦ ?_
  have hr : force v (r v v) r = r := by
    funext i u
    simp only [force]
    split
    · grind
    · rfl
  change _ = f r + f (force v (!(r v v)) r)
  cases h : r v v <;> rw [h] at hr <;> simp [hr, add_comm]

theorem correct (s : Bits n) (v : Fin n) (r : Tape n) :
    target g p (v.val+1) (force v (s v) r) s = target g p v.val r s := by
  funext c
  cases h : owner g p c with
  | none => simp [target, h]
  | some u =>
    simp only [target, h]
    by_cases hu : u = v
    · subst u
      have ha : active v.val r v = ∅ := by simp [active]
      have ht : (enlarge (active v.val r v) v s (r v v)).card ≤ 1 := by
        unfold enlarge
        split <;> simp [ha]
      rw [singleton_signal g p s _ ht, enlarge, ite_eq_left (by simp [force])]
      exact clean g p s c v h _ (outside _ _ _)
    have hx : (u.val < v.val+1) = (u.val < v.val) := by apply propext; omega
    simp [active, force, hu, hx]

variable (D : Observer g n p) (χ : ProbComp (ZMod q)) (R : ℕ)
local notation "U" => UniformInterval.draw q R

def attempt (v : Fin n) (b : Bool) :=
  Color.mix fun r : Tape n ↦ test g p (v.val+1) (force v b r) D

def guess (v : Fin n) (X : Raw) :=
  signedChoice (attempt g p D v true X) (attempt g p D v false X)

def key (s : Bits n) : ProbComp Raw := do
  let X ← Twin.fixed χ M s
  return (X.1, X.2 + signal g p s ∅)

noncomputable def success (s : Bits n) (v : Fin n) :=
  (Pr[= s v | key g p χ s >>= guess g p D v]).toReal

theorem attempt_eq (s : Bits n) (v : Fin n) (b : Bool) :
    score (key g p U s) (attempt g p D v b) =
      𝔼 r, score (Twin.fixed U M s) (view g p (v.val+1) (force v b r) D s) := by
  rw [attempt, Square.mix_score]
  refine Finset.expect_congr rfl fun r _ ↦ ?_
  unfold score
  rw [← probOutput_congr rfl (law g p (v.val+1) (force v b r) R D s)]
  simp only [key, experiment, Twin.fixed, rows, bind_assoc, pure_bind]

set_option maxHeartbeats 800000 in
theorem step (s : Bits n) (v : Fin n) :
    success g p D U s v - 1/2 =
      stage g p U D s v.val - stage g p U D s (v.val+1) := by
  have hc : score (key g p U s) (attempt g p D v (s v)) = stage g p U D s v.val := by
    rw [attempt_eq, stage]
    refine Finset.expect_congr rfl fun r _ ↦ ?_
    apply congrArg (score (Twin.fixed U M s))
    funext X
    simp only [view, correct]
  have ha : score (key g p U s) (attempt g p D v true) +
      score (key g p U s) (attempt g p D v false) = 2 * stage g p U D s (v.val+1) := by
    rw [attempt_eq, attempt_eq]
    exact average v (fun r ↦ score (Twin.fixed U M s) (view g p (v.val+1) r D s))
  have he : (Pr[= true | key g p U s >>= guess g p D v]).toReal =
      (score (key g p U s) (attempt g p D v true) + 1 -
        score (key g p U s) (attempt g p D v false)) / 2 := by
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

theorem telescope (s : Bits n) :
    ∑ v, (success g p D U s v - 1/2) =
      score (Twin.fixed U M s) (observe g p D s ∅) -
      score (Twin.fixed U M s) (endpoint g p D) := by
  simp_rw [step]
  rw [← first, ← last, Finset.sum_fin_eq_sum_range,
    ← Finset.sum_range_sub' (stage g p U D s) n]
  apply Finset.sum_congr rfl
  intro j hj
  rw [dite_eq_left (Finset.mem_range.mp hj)]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original
