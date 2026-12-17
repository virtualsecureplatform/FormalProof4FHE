import FormalProof4FHE.LWE.GSWOneCircularTangentTiltFamily

/-! # Binary guesses perturb precisely the pairs inside a mismatch set -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique
open Recycle Restriction Prediction GSWSelfKey Interaction Twin

variable {q d : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (a : ℕ)
  (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool)

def guesses (g : Bits d) : Vec q d := -binaryEmbed g

def guessAt (s : Bits d) : Groups d ≃ Bits d :=
  (show Groups d ≃ Bits d from {
    toFun := fun S i ↦ decide (i ∈ S)
    invFun := fun b ↦ Finset.univ.filter fun i ↦ b i = true
    left_inv := by intro S; ext; simp
    right_inv := by intro b; funext i; simp }).trans (Parity.flipBy s)

def sign (s : Bits d) (i : Fin d) : ZMod q := if s i then 1 else -1

def offset (s : Bits d) (S : Groups d) : Vec q d :=
  fun i ↦ if i ∈ S then sign s i else 0

omit [NeZero q] in
theorem guess_offset (s : Bits d) (S : Groups d) :
    guesses (q := q) (guessAt s S) + binaryEmbed s = offset s S := by
  funext i
  by_cases h : i ∈ S <;> cases he : s i <;>
    simp [guesses, guessAt, Parity.flipBy, Parity.combine, offset, sign, binaryEmbed, h, he]

omit [NeZero q] in
theorem edge (s : Bits d) (S : Groups d) (c : Fin (d.choose 2)) :
    outer a (offset (q := q) s S) c =
      if (Half.pair c).1 ∈ S ∧ (Half.pair c).2 ∈ S
      then 2^a * sign s (Half.pair c).1 * sign s (Half.pair c).2 else 0 := by
  by_cases h : (Half.pair c).1 ∈ S <;> by_cases j : (Half.pair c).2 ∈ S <;>
    simp [outer, offset, h, j]

noncomputable def response (S : Groups d) := 𝔼 s, bias χ a K s (offset s S)

theorem small (S : Groups d) (h : S.card ≤ 1) :
    response χ a K S = value a χ K 0 := by
  rw [response, ← marginal]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  have he : outer a (offset (q := q) s S) = outer a (0 : Vec q d) := by
    funext c
    obtain ⟨i,j,hij,rfl⟩ := Triangle.covers c
    rw [edge, Half.pair_rank]
    have hn : ¬ (i ∈ S ∧ j ∈ S) :=
      fun h' ↦ hij.ne (Finset.card_le_one.mp h i h'.1 j h'.2)
    simp [hn, outer]
  unfold Twin.bias shift
  rw [he]

noncomputable def power (S : Groups d) := 𝔼 s, (bias χ a K s (offset s S))^2

theorem cube :
    (𝔼 S, power χ a K S) =
      4 * LearningWithErrors.realAdvantage (binary d (d.choose 2 + d.choose 2) χ)
        (Twin.test a K guesses) := by
  rw [← exact_energy, Twin.energy]
  unfold power
  rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    Fintype.card_congr (guessAt s)]
  conv_rhs => rw [← Equiv.sum_comp (guessAt s)]
  simp_rw [guess_offset]

theorem middle_count (d : ℕ) : 2^d ≤ (d+1) * d.choose (d/2) := by
  calc
    _ = ∑ j ∈ Finset.range (d+1), d.choose j := (Nat.sum_range_choose d).symm
    _ ≤ ∑ _j ∈ Finset.range (d+1), d.choose (d/2) :=
      Finset.sum_le_sum fun j _ ↦ Nat.choose_le_middle j d
    _ = _ := by simp

theorem layer_bound (j L : ℕ) (hj : j ≤ d) (hl : 2^d ≤ L * d.choose j) :
    mean (power χ a K) j ≤ (L : ℝ) * (𝔼 S, power χ a K S) := by
  have hn (S : Groups d) : 0 ≤ power χ a K S :=
    Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  have hs := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (layer d j)) (fun S _ _ ↦ hn S)
  have hp : (0 : ℝ) < d.choose j := by exact_mod_cast Nat.choose_pos hj
  have ht : (2:ℝ)^d ≤ L * (d.choose j : ℝ) := by exact_mod_cast hl
  rw [mean, Fintype.expect_eq_sum_div_card, Fintype.card_finset, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, ← mul_div_assoc, div_le_div_iff₀ hp (by positivity)]
  calc
    _ ≤ (∑ S, power χ a K S) * ((L : ℝ) * d.choose j) :=
      mul_le_mul hs ht (by positivity) (Finset.sum_nonneg fun S _ ↦ hn S)
    _ = _ := by ring

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique
