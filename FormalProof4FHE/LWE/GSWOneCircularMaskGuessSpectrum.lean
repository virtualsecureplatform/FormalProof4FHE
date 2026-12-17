import FormalProof4FHE.LWE.GSWOneCircularMaskGuessFamily
import FormalProof4FHE.LWE.GSWOneCircularSearchEnergy

/-! # Walsh expansion of the complete stored-key gap over the binary guesses -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Menu.Guess.Spectrum
open Restriction Prediction GSWSampling GSWSelfKey Tangent Tangent.Clique Extrapolate

variable {q d n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p) (e : Block.Pool.LayoutAt d n)
local notation "M" => errorCount g n p
local notation "B" => Bits d
local notation "S₀" => LearningWithErrors.distr (binary d (M+M) χ)
local notation "U₀" => LearningWithErrors.uniformDistr (binary d (M+M) χ)

noncomputable def term (s : Bits n) (w : Bits d) :=
  (Parity.walsh w ((join e Bool).symm s).1 : ℝ) *
    𝔼 u, (Parity.walsh w u : ℝ) * Menu.bias g p χ D (model g p e u) s

theorem hit (s : Bits n) :
    phase g p (model g p e ((join e Bool).symm s).1) s = Direct.signal g p s ∅ := by
  rw [model, tangent_phase, Equiv.apply_symm_apply, sub_self]
  have hz : Layout.cross g n p 0 = 0 := by
    funext j
    unfold Layout.cross
    refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) j <;> simp <;> rfl
  rw [hz, sub_zero]

theorem invert (s : Bits n) :
    (∑ w, term g p χ D e s w) = Menu.value g p χ D s (Direct.signal g p s ∅) -
      Menu.value g p χ D s 0 := by
  simp only [term, Finset.mul_expect, ← mul_assoc, ← Finset.expect_sum_comm,
    ← Finset.sum_mul, SearchFiber.orthogonal]
  rw [Fintype.expect_eq_sum_div_card]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [mul_div_cancel_left₀ _ (by positivity), Menu.bias, hit]

theorem origin : Direct.curve g p χ D ∅ = 𝔼 s, ∑ w, term g p χ D e s w := by
  simp_rw [invert]
  rw [Mask.signed]
  unfold offsetMean
  rw [Finset.expect_comm]
  simp only [Menu.value, contrast, Finset.expect_sub_distrib, add_zero]

theorem parseval (s : Bits n) :
    (∑ w, (term g p χ D e s w)^2) =
      𝔼 u, (Menu.bias g p χ D (model g p e u) s)^2 := by
  have h (w : B) : (Parity.walsh w ((join e Bool).symm s).1 : ℝ)^2 = 1 := by
    rcases Parity.unit w ((join e Bool).symm s).1 with h | h <;> norm_num [h]
  simp only [term, mul_pow, h, one_mul, Fintype.expect_eq_sum_div_card]
  exact SearchFiber.parseval (fun u ↦ Menu.bias g p χ D (model g p e u) s)

theorem energy :
    (𝔼 s, ∑ w, (term g p χ D e s w)^2) =
      16 * LearningWithErrors.realAdvantage (binary d (M+M) χ) (trial g p D e) := by
  rw [← Guess.energy]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [parseval]
  symm
  refine Fintype.expect_equiv (guessAt ((join e Bool).symm s).1) _ _ fun T ↦ ?_
  rw [Menu.bias, match_phase]
  rfl

variable (A : Bits n → Finset (Bits d))

noncomputable def size :=
  Real.sqrt (Real.sqrt (16 * LearningWithErrors.realAdvantage
    (binary d (M+M) χ) (trial g p D e)))

local notation "t" => size g p χ D e
local notation "c" => term g p χ D e

theorem fourth : t^4 = 𝔼 s, ∑ w, (c s w)^2 := by
  rw [energy, size, show (4:ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (mul_nonneg (by norm_num) (advantage_nonneg _ _))]

noncomputable def retained (s : Bits n) (w : Bits d) :=
  if w ∉ A s ∧ t / (Fintype.card B : ℝ) < |c s w| ∧ |c s w| < t^3 then c s w else 0

noncomputable def tail := 𝔼 s, ∑ w, retained g p χ D e A s w

theorem discarded (s : Bits n) (w : Bits d) :
    |c s w - retained g p χ D e A s w| * t^3 ≤
      (c s w)^2 + t^4 / (Fintype.card B : ℝ) + (if w ∈ A s then t^6 else 0) := by
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hp : 0 ≤ (if w ∈ A s then t^6 else 0) := by split <;> positivity
  unfold retained
  split
  · rw [sub_self, abs_zero, zero_mul]
    positivity
  next h =>
    rw [sub_zero]
    by_cases hh : t^3 ≤ |c s w|
    · exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans
        (by rw [← sq, sq_abs]; exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right hp))
    by_cases hw : w ∈ A s
    · rw [ite_eq_left hw]
      refine (mul_le_mul_of_nonneg_right (lt_of_not_ge hh).le (by positivity)).trans ?_
      rw [← pow_add]
      exact le_add_of_nonneg_left (by positivity)
    have hl : |c s w| ≤ t / (Fintype.card B : ℝ) :=
      le_of_not_gt fun h' ↦ h ⟨hw,h',lt_of_not_ge hh⟩
    refine (mul_le_mul_of_nonneg_right hl (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, ← pow_succ']
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (le_add_of_nonneg_right hp)

theorem absolute_bound :
    (𝔼 s, ∑ w, |c s w - retained g p χ D e A s w|) ≤
      2 * t + (𝔼 s, ((A s).card : ℝ)) * t^3 := by
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  rcases ht.eq_or_lt with hz | hp
  · have he := (fourth g p χ D e).symm
    rw [← hz, zero_pow (by decide : 4 ≠ 0), Fintype.expect_eq_sum_div_card,
      div_eq_zero_iff] at he
    have hs := Finset.sum_eq_zero_iff_of_nonneg (fun s _ ↦
      Finset.sum_nonneg (fun w _ ↦ sq_nonneg (c s w))) |>.mp
      (he.resolve_right (by positivity))
    have hc (s : Bits n) (w : Bits d) : c s w = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (c s i))).mp
        (hs s (Finset.mem_univ _)) w (Finset.mem_univ _)
      exact sq_eq_zero_iff.mp h
    simp [retained, hc, ← hz]
  apply (mul_le_mul_iff_left₀ (pow_pos hp 3)).mp
  rw [Finset.expect_mul]
  have hs (s : Bits n) :
      (∑ w, |c s w - retained g p χ D e A s w|) * t^3 ≤
        (∑ w, (c s w)^2) + t^4 + ((A s).card : ℝ) * t^6 := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun w _ ↦ discarded g p χ D e A s w).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_div_cancel₀ _ (by positivity), ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  refine (Finset.expect_le_expect fun s _ ↦ hs s).trans_eq ?_
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib, ← fourth,
    Finset.expect_const Finset.univ_nonempty, ← Finset.expect_mul]
  ring

theorem bound :
    |Direct.curve g p χ D ∅ - tail g p χ D e A| ≤
      2 * t + (𝔼 s, ((A s).card : ℝ)) * t^3 := by
  rw [origin g p χ D e, tail, ← Finset.expect_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (le_trans ?_ (absolute_bound g p χ D e A))
  exact Finset.expect_le_expect fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Menu.Guess.Spectrum
