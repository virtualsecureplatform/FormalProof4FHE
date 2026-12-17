import FormalProof4FHE.LWE.GSWOneCircularDirectRandomSkip

/-! # Predicting only on the complement of the random pinned set -/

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

open GSWStoredSecurityView GSWMixedStoredView

def predictStored (v : Fin n) (X : StoredView g n p) :=
  guess h S g p D v (readView g (maskingView g X))

def game (v : Fin d) : ProbComp Bool := do
  let x ← keygen (n := n) (p := p) g χ
  let b ← predictStored h S g p D (v.castLE h) x.1
  return decide (b = x.2 (v.castLE h))

theorem wins (s : Bits n) (v : Fin n) :
    (Pr[= true | (do
      let X ← fixedRealView (n := n) (p := p) g χ s
      let b ← predictStored h S g p D v (storeTranscript g X)
      return decide (b = s v) : ProbComp Bool)]).toReal = success h S g p D χ s v := by
  simp only [predictStored, readView_storeTranscript]
  have hx := SharedRandomness.evalDist_bind_eq_of_evalDist_eq (key_law g p χ s) (guess h S g p D v)
  unfold success
  rw [← probOutput_congr rfl hx]
  have he : evalDist ((fun b ↦ decide (b = s v)) <$> (fixedRealView g χ s >>= guess h S g p D v)) =
      evalDist (do
        let X ← fixedRealView g χ s
        let b ← guess h S g p D v X
        return decide (b = s v)) := by simp [monad_norm]
  rw [← probOutput_congr rfl he, probOutput_map, ← probEvent_eq_eq_probOutput]
  simp


theorem game_eq (v : Fin d) :
    (Pr[= true | game h S g p D χ v]).toReal =
      𝔼 s, success h S g p D χ s (v.castLE h) := by
  unfold game
  rw [probOutput_congr rfl (SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (keygen_realView_evalDist g χ) _)]
  simp only [bind_assoc, pure_bind]
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal, ← Fintype.expect_eq_sum_div_card]
  exact Finset.expect_congr rfl fun s _ ↦ wins h S g p D χ s (v.castLE h)

theorem flat (s : Bits n) (i : Fin d) (hi : i ∈ S) :
    scoreAt h S g p D χ s i.val = scoreAt h S g p D χ s (i.val+1) := by
  refine Finset.expect_congr rfl fun r _ ↦ ?_
  have he : active i.val (skip h S r) = active (i.val+1) (skip h S r) := by
    funext v
    by_cases hv : v = i.castLE h
    · subst v
      have hm : i.castLE h ∈ S.map (Fin.castLEEmb h) := Finset.mem_map.mpr ⟨i,hi,rfl⟩
      ext u
      by_cases hu : u = i.castLE h <;> simp [active, skip, hm, hu]
    have hv' : v.val ≠ i.val := fun e ↦ hv (Fin.ext e)
    have hj : v.val < i.val ↔ v.val < i.val+1 := by omega
    simp [active, hj]
  apply congrArg (score (Twin.fixed χ M s))
  funext X
  have ht : target g p i.val (skip h S r) s = target g p (i.val+1) (skip h S r) s := by
    funext c
    simp only [target, he]
  simp only [view, ht]

theorem telescoping (s : Bits n) :
    (∑ i ∈ Sᶜ, (success h S g p D U s (i.castLE h) - 1/2)) =
      scoreAt h S g p D U s 0 - scoreAt h S g p D U s d := by
  let f := scoreAt h S g p D U s
  simp_rw [step]
  change (∑ i ∈ Sᶜ, (f i.val - f (i.val+1))) = f 0 - f d
  have he : ∑ i ∈ S, (f i.val - f (i.val+1)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ sub_eq_zero.mpr (flat h S g p D U s i hi)
  have ht := Finset.sum_add_sum_compl S (fun i ↦ f i.val - f (i.val+1))
  rw [he, zero_add] at ht
  rw [ht, Finset.sum_fin_eq_sum_range, ← Finset.sum_range_sub' f d]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [dite_eq_left (Finset.mem_range.mp hi)]

theorem distance (s : Bits n) (v : Fin n) :
    |success h S g p D W s v - success h S g p D U s v| ≤ (M:ℝ) * (1/2:ℝ)^rounds := by
  let K := fun X : Raw ↦ guess h S g p D v (X.1, X.2 + signal g p s ∅)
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


noncomputable def groupBias :=
  ∑ i ∈ Sᶜ, ((Pr[= true | game h S g p D χ i]).toReal - 1/2)

theorem bias_eq :
    groupBias h S g p D χ =
      𝔼 s, ∑ i ∈ Sᶜ, (success h S g p D χ s (i.castLE h) - 1/2) := by
  rw [groupBias, Finset.expect_sum_comm]
  simp_rw [game_eq, Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]

theorem score_distance_at (s : Bits n) (j : ℕ) :
    |scoreAt h S g p D W s j - scoreAt h S g p D U s j| ≤ (M:ℝ) * (1/2:ℝ)^rounds := by
  rw [scoreAt, scoreAt, ← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty
    fun _ _ ↦ score_distance R rounds s _)

theorem bounded :
    |curve g p W D ∅ - (𝔼 s, residual h g p D W S s) - groupBias h S g p D W| ≤
      ((d:ℝ)+2) * ((M:ℝ) * (1/2:ℝ)^rounds) := by
  rw [curve, bias_eq, ← Finset.expect_sub_distrib, ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_)
  rw [finish, sub_sub_sub_cancel_right, ← start h S]
  have a := score_distance_at h S g p D R rounds s 0
  have b := score_distance_at h S g p D R rounds s d
  have c := (Finset.abs_sum_le_sum_abs _ Sᶜ).trans
    (Finset.sum_le_sum (fun i _ ↦ distance h S g p D R rounds s (i.castLE h)))
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_sub_distrib] at c
  have hc := c.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show (Sᶜ).card ≤ d by simpa using Finset.card_le_univ Sᶜ)) (by positivity))
  have he := telescoping h S g p D R s
  rw [Finset.sum_sub_distrib] at he ⊢
  rw [abs_le] at a b hc ⊢
  constructor <;> linarith

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame.Shared.Random
