import FormalProof4FHE.LWE.GSWOneCircularDirectOriginalLaterFamily

/-! # Sharing all guesses when comparing two independent LWE batches -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame.Shared
open GSWSampling GSWSelfKey Prediction Restriction Interaction GSWQuadraticPreimageGSW Extrapolate
  BinaryGuessCheck

variable {q n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)

section Conditioning
variable (s : Bits n) (f : Tape n → ℝ)

theorem pin_step (v : Fin n) (r : Tape n) :
    pin (v.val+1) s (force v (s v) r) = pin v.val s r := by
  funext u i
  by_cases h : u = v
  · subst u
    simp [pin, force]
  · have he : v.val + 1 ≤ u.val ↔ v.val ≤ u.val := by omega
    simp [pin, force, h, he]

noncomputable def avg (j : ℕ) := 𝔼 r, f (pin j s r)
noncomputable def moment (j : ℕ) := 𝔼 r, (f (pin j s r))^2

theorem branch_sum (v : Fin n) :
    avg s f v.val + (𝔼 r, f (pin (v.val+1) s (force v (!(s v)) r))) =
      2 * avg s f (v.val+1) := by
  have h := Original.average v (fun r ↦ f (pin (v.val+1) s r))
  unfold avg
  conv_lhs => lhs; arg 2; ext r; rw [← pin_step s v r]
  cases s v <;> simp only [Bool.not_false, Bool.not_true] <;> first | exact h | exact (add_comm _ _).trans h

theorem variance_step (v : Fin n) :
    moment s f v.val - (avg s f v.val)^2 +
      2 * (avg s f v.val - avg s f (v.val+1))^2 ≤
        2 * (moment s f (v.val+1) - (avg s f (v.val+1))^2) := by
  have hb := branch_sum s f v
  have he := branch_sum s (fun r ↦ (f r)^2) v
  have ht := mean_square (fun r ↦ f (pin (v.val+1) s (force v (!(s v)) r)))
  rw [show (𝔼 r, f (pin (v.val+1) s (force v (!(s v)) r))) =
    2 * avg s f (v.val+1) - avg s f v.val by linarith only [hb]] at ht
  change moment s f v.val + _ = 2 * moment s f (v.val+1) at he
  linarith only [ht, he]

theorem moment_le {j d : ℕ} (hj : j ≤ d) (hd : d ≤ n) :
    moment s f j ≤ 2^(d-j) * moment s f d := by
  induction d, hj using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    let v : Fin n := ⟨t,hd⟩
    have he := branch_sum s (fun r ↦ (f r)^2) v
    change moment s f t + _ = 2 * moment s f (t+1) at he
    have hm : moment s f t ≤ 2 * moment s f (t+1) := by
      rw [← he]
      exact le_add_of_nonneg_right (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)
    rw [Nat.succ_sub ht, pow_succ, mul_assoc]
    exact (ih (by omega)).trans (mul_le_mul_of_nonneg_left hm (by positivity))

theorem weighted {d : ℕ} (hd : d ≤ n) :
    (∑ i ∈ Finset.range d, 2^(i+1) * (avg s f i - avg s f (i+1))^2) ≤
      2^d * (moment s f d - (avg s f d)^2) := by
  induction d with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul]
    exact sub_nonneg.mpr (mean_square (fun r ↦ f (pin 0 s r)))
  | succ t ih =>
    have ht := variance_step s f ⟨t,hd⟩
    simp only at ht
    rw [Finset.sum_range_succ, pow_succ]
    apply le_trans (add_le_add (ih (by omega)) le_rfl)
    linear_combination (2:ℝ)^t * ht

end Conditioning

variable (D : Observer g n p) (χ : ProbComp (ZMod q))

noncomputable def responseAt (s : Bits n) (r : Tape n) :=
  score (Twin.fixed χ M s) (move g p D r) - score (Twin.fixed χ M s) (liftObserver g n p D)

theorem avg_eq (s : Bits n) (j : ℕ) :
    avg s (responseAt g p D χ s) j =
      stage g p χ D s j - score (Twin.fixed χ M s) (liftObserver g n p D) := by
  rw [← score_eq, partialTest, Square.mix_score]
  simp only [avg, responseAt, Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]

noncomputable def energy (j : ℕ) := 𝔼 s, moment s (responseAt g p D χ s) j

theorem stage_bound {j d : ℕ} (hj : j ≤ d) (hd : d ≤ n) :
    (𝔼 s, (stage g p χ D s j - score (Twin.fixed χ M s) (liftObserver g n p D))^2) ≤
      2^(d-j) * energy g p D χ d := by
  rw [energy, Finset.mul_expect]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [← avg_eq]
  exact (mean_square (fun r ↦ responseAt g p D χ s (pin j s r))).trans
    (moment_le s _ hj hd)

theorem weighted_bound {d : ℕ} (hd : d ≤ n) :
    (𝔼 s, ∑ i ∈ Finset.range d, 2^(i+1) *
      (stage g p χ D s i - stage g p χ D s (i+1))^2) ≤ 2^d * energy g p D χ d := by
  rw [energy, Finset.mul_expect]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  have he := weighted s (responseAt g p D χ s) hd
  simp_rw [avg_eq, sub_sub_sub_cancel_right] at he
  exact he.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by positivity))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame.Shared
