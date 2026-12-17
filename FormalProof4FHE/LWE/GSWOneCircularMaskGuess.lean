import FormalProof4FHE.LWE.GSWOneCircularMaskMenuFamily

/-! # Full stored-key simulations indexed by the set of incorrect guesses -/

open OracleComp Matrix
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Menu.Guess
open Restriction Prediction GSWSampling GSWSelfKey Tangent Tangent.Clique Interaction Extrapolate

variable {q d n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p) (e : Block.Pool.LayoutAt d n)
local notation "M" => errorCount g n p
local notation "S₀" => LearningWithErrors.distr (binary d (M+M) χ)
local notation "U₀" => LearningWithErrors.uniformDistr (binary d (M+M) χ)

def model (u : Bits d) := tangent g p e fun b ↦ binaryEmbed (join e Bool (u,b))

def trial := Color.mix fun u ↦ Menu.test g p D (model g p e u)

def perturb (s : Bits n) (T : Groups d) : Fin n → ZMod q :=
  join e _ (Clique.offset ((join e Bool).symm s).1 T, 0)

def shifted (s : Bits n) (T : Groups d) :=
  Direct.signal g p s ∅ - Layout.cross g n p (perturb e s T)

theorem match_phase (s : Bits n) (T : Groups d) :
    phase g p (model g p e (guessAt ((join e Bool).symm s).1 T)) s =
      shifted g p e s T := by
  rw [model, tangent_phase, shifted]
  congr 2
  obtain ⟨⟨a,b⟩,rfl⟩ := (join e Bool).surjective s
  simp only [perturb, Equiv.symm_apply_apply, ← guess_offset, guesses]
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j <;> simp [join, binaryEmbed, sub_eq_neg_add]

noncomputable def effect (s : Bits n) (T : Groups d) :=
  Menu.value g p χ D s (shifted g p e s T) - Menu.value g p χ D s 0

theorem energy :
    (𝔼 s, 𝔼 T, (effect g p χ D e s T)^2) =
      16 * LearningWithErrors.realAdvantage (binary d (M+M) χ) (trial g p D e) := by
  have h : (𝔼 s, 𝔼 T, (effect g p χ D e s T)^2) = 16 * delta S₀ U₀ (trial g p D e) := by
    rw [trial, Color.mix_delta, Finset.mul_expect]
    simp_rw [← Menu.energy]
    conv_rhs => rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun s _ ↦ ?_
    refine Fintype.expect_equiv (guessAt ((join e Bool).symm s).1) _ _ fun T ↦ ?_
    rw [Menu.bias, match_phase]
    rfl
  rw [advantage_eq_boolDistAdvantage]
  change _ = 16 * |delta S₀ U₀ (trial g p D e)|
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 16), ← abs_mul, ← h]
  exact (abs_of_nonneg (Finset.expect_nonneg fun _ _ ↦
    Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)).symm

noncomputable def price (A : Finset (Groups d)) := (2:ℝ)^d / A.card

noncomputable def weight (A : Finset (Groups d)) (T : Groups d) :=
  if T ∈ A then price A else 0

theorem average_weight (A : Finset (Groups d)) (F : Groups d → ℝ) :
    (𝔼 T, weight A T * F T) = 𝔼 T ∈ A, F T := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_finset, Fintype.card_fin,
    Finset.expect_eq_sum_div_card]
  simp only [weight, ite_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, ← Finset.mul_sum, price, Nat.cast_pow, Nat.cast_ofNat]
  by_cases h : (A.card : ℝ) = 0
  · simp [h]
  field_simp

theorem square_weight (A : Finset (Groups d)) :
    (𝔼 T, (weight A T)^2) = price A := by
  simp only [sq, average_weight]
  by_cases h : A.Nonempty
  · refine (Finset.expect_congr rfl fun T ht ↦ ite_eq_left ht).trans
      (Finset.expect_const h _)
  simp [Finset.not_nonempty_iff_eq_empty.mp h, price]

variable (A : Bits n → Finset (Groups d))

noncomputable def change :=
  𝔼 s, 𝔼 T ∈ A s, (Menu.value g p χ D s (Direct.signal g p s ∅) -
    Menu.value g p χ D s (shifted g p e s T))

theorem conditioned (ha : ∀ s, (A s).Nonempty) :
    (Direct.curve g p χ D ∅ - change g p χ D e A)^2 ≤ (𝔼 s, price (A s)) *
      (16 * LearningWithErrors.realAdvantage (binary d (M+M) χ) (trial g p D e)) := by
  have h := Twin.second (fun s ↦ weight (A s)) (effect g p χ D e)
  simp only [average_weight, square_weight, energy] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  rw [Mask.signed]
  unfold offsetMean
  rw [Finset.expect_comm, change, ← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  simp only [contrast, effect, Finset.expect_sub_distrib, Finset.expect_const (ha s)]
  simp only [Menu.value, add_zero]
  ring

theorem middle_price : price (layer d (d/2)) ≤ (d:ℝ) + 1 := by
  rw [price, count, div_le_iff₀ (by exact_mod_cast Nat.choose_pos (Nat.div_le_self d 2))]
  exact_mod_cast middle_count d

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Menu.Guess
