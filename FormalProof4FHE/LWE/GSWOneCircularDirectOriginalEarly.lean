import FormalProof4FHE.LWE.GSWOneCircularDirectOriginalPrefix

/-! # Only the first d predictions remain after a dimension-d LWE comparison -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame
open GSWSampling GSWSelfKey Prediction Restriction Interaction GSWQuadraticPreimageGSW Extrapolate
  BinaryGuessCheck

variable {q n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)

variable (D : Observer g n p) (χ : ProbComp (ZMod q)) (R rounds : ℕ)
  {d : ℕ} (h : d ≤ n)
local notation "U" => UniformInterval.draw q R
local notation "W" => UniformInterval.sample q R rounds

noncomputable def early :=
  𝔼 s, ∑ v : Fin d, (success g p D χ s (v.castLE h) - 1/2)

theorem telescope_to (s : Bits n) :
    ∑ v : Fin d, (success g p D U s (v.castLE h) - 1/2) =
      score (Twin.fixed U M s) (observe g p D s ∅) -
        score (Twin.fixed U M s) (partialTest g p D d s) := by
  simp_rw [step]
  rw [← first, score_eq, Finset.sum_fin_eq_sum_range,
    ← Finset.sum_range_sub' (stage g p U D s) d]
  apply Finset.sum_congr rfl
  intro j hj
  rw [dite_eq_left (Finset.mem_range.mp hj)]
  rfl

theorem difference :
    curve g p χ D ∅ - 2 * gap g p D χ h d =
      𝔼 s, (score (Twin.fixed χ M s) (observe g p D s ∅) -
        score (Twin.fixed χ M s) (partialTest g p D d s)) := by
  rw [identity g p D χ h d le_rfl, curve, ← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [score_eq, sub_sub_sub_cancel_right]

theorem exact :
    curve g p U D ∅ - 2 * gap g p D U h d = early g p D U h := by
  rw [difference, early]
  exact Finset.expect_congr rfl fun s _ ↦ (telescope_to g p D R h s).symm

theorem bounded :
    |curve g p W D ∅ - 2 * gap g p D W h d - early g p D W h| ≤
      ((d:ℝ)+2) * ((M:ℝ) * (1/2:ℝ)^rounds) := by
  rw [difference, early, ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_)
  have h₁ := score_distance R rounds s (observe g p D s ∅)
  have h₂ := score_distance R rounds s (partialTest g p D d s)
  have h₃ := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
    (Finset.sum_le_sum (fun v : Fin d ↦ fun _ ↦ success_distance g p D R rounds s (v.castLE h)))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_sub_distrib] at h₃
  have he := telescope_to g p D R h s
  rw [Finset.sum_sub_distrib] at he ⊢
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith

open GSWStoredSecurityView

def game [NeZero d] : ProbComp Bool := do
  let x ← keygen (n := n) (p := p) g χ
  let v ← $ᵗ Fin d
  let b ← predictStored g p D (v.castLE h) x.1
  return decide (b = x.2 (v.castLE h))

theorem game_eq [NeZero d] :
    early g p D χ h = (d:ℝ) * ((Pr[= true | game g p D χ h]).toReal - 1/2) := by
  unfold game
  rw [probOutput_congr rfl (SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (keygen_realView_evalDist g χ) _)]
  simp only [bind_assoc, pure_bind]
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal, ← Fintype.expect_eq_sum_div_card,
    ← Finset.expect_const (s := Finset.univ (α := Bits n)) Finset.univ_nonempty (1/2 : ℝ),
    ← Finset.expect_sub_distrib, Finset.mul_expect]
  unfold early
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [probOutput_bind_bind_swap, BlockBinary.probOutput_bind_uniform_fintype_toReal,
    Fintype.card_fin, mul_sub, mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne d), Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact congrArg (· - (d:ℝ) * (1/2)) (Finset.sum_congr rfl fun v _ ↦
    (wins g p D χ s (v.castLE h)).symm)

theorem reduction [NeZero d] :
    advantage g n p W D ≤ 2 * |gap g p D W h d| +
      (d:ℝ) * |(Pr[= true | game g p D W h]).toReal - 1/2| +
      ((d:ℝ)+2) * ((M:ℝ) * (1/2:ℝ)^rounds) := by
  rw [← origin]
  have he := bounded g p D R rounds h
  rw [game_eq] at he
  generalize curve g p W D ∅ = a, gap g p D W h d = b,
    (Pr[= true | game g p D W h]).toReal - 1/2 = c at *
  have hb := abs_le.mp (le_refl |b|)
  have hc := mul_le_mul_of_nonneg_left (abs_le.mp (le_refl |c|)).1 (Nat.cast_nonneg (α := ℝ) d)
  have hd := mul_le_mul_of_nonneg_left (le_abs_self c) (Nat.cast_nonneg (α := ℝ) d)
  rw [abs_le] at he ⊢
  constructor <;> linarith

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame
