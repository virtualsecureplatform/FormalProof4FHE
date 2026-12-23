import FormalProof4FHE.LWE.GSWOneCircularDirectOriginalSharedFamily

/-! # A single bound on conditional squared prediction biases before the cutoff -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame.Shared
open GSWSampling GSWSelfKey Prediction Restriction Interaction GSWQuadraticPreimageGSW Extrapolate
  BinaryGuessCheck

variable {q n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)

variable (D : Observer g n p) (χ : ProbComp (ZMod q)) {d : ℕ} (h : d ≤ n)

theorem full :
    (advantage g n p χ D)^2 ≤ 2^d * (16 *
      LearningWithErrors.realAdvantage (binary d (M+M) χ) (double g p D h)) := by
  rw [← bound, ← origin, sq_abs, curve]
  have he := stage_bound g p D χ (Nat.zero_le d) h
  simp_rw [first, Nat.sub_zero] at he
  exact (mean_square _).trans he

include h in
theorem block {j : ℕ} (hj : j < d) :
    (𝔼 s, ∑ i ∈ Finset.Ico j d,
      (stage g p χ D s i - stage g p χ D s (i+1))^2) ≤
        2^(d-(j+1)) * energy g p D χ d := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^(j+1))
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hj, Finset.mul_expect]
  refine le_trans ?_ (weighted_bound g p D χ h)
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (show Finset.Ico j d ⊆ Finset.range d from fun i hi ↦
      Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2) (fun _ _ _ ↦ by positivity))
  refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (Finset.mem_Ico.mp hi).1 1)

variable (R rounds : ℕ)
local notation "W" => UniformInterval.sample q R rounds

noncomputable def loss (s : Bits n) (i : ℕ) :=
  if hi : i < n then (success g p D χ s ⟨i,hi⟩ - 1/2)^2 else 0

include h in
theorem interval {j : ℕ} (hj : j < d) :
    (𝔼 s, ∑ i ∈ Finset.Ico j d, loss g p D W s i) ≤
      2^(d-j) * energy g p D W d +
        ((d-j:ℕ):ℝ) * (18 * ((M:ℝ) * (1/2:ℝ)^rounds)^2) := by
  rw [show d-j = d-(j+1)+1 by omega, pow_succ', mul_assoc,
    show d-(j+1)+1 = d-j by omega]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left
    (block g p D W h hj) (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
  rw [Finset.mul_expect, ← Finset.expect_const (s := Finset.univ (α := Bits n))
    Finset.univ_nonempty (((d-j:ℕ):ℝ) * (18 * ((M:ℝ) * (1/2:ℝ)^rounds)^2)),
    ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  have ht : ((d-j:ℕ):ℝ) * (18 * ((M:ℝ) * (1/2:ℝ)^rounds)^2) =
      ∑ _i ∈ Finset.Ico j d, 18 * ((M:ℝ) * (1/2:ℝ)^rounds)^2 := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [ht, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  let v : Fin n := ⟨i, lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 h⟩
  rw [loss, dite_eq_left v.isLt]
  change (success g p D W s v - 1/2)^2 ≤ 2 * (change g p D W s v)^2 + _
  have he := approximation g p D R rounds s v
  generalize success g p D W s v = a, change g p D W s v = b,
    (M:ℝ) * (1/2:ℝ)^rounds = e at *
  have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hs
  nlinarith [sq_nonneg (a - 1/2 - 2*b)]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame.Shared
