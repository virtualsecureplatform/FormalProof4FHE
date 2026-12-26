import FormalProof4FHE.LWE.GSWOneCircularWordDitherColumn

/-! # Using nearly half of the mask entries under a binary secret -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WordBudget
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot smaller)
open Finset
open WordDither (Ready Local)
open NativeWord (ones select)

/-! ## A penalty for secrets with few set bits -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)

def words (i : ℕ) := (i+1)^5 - (i+1)^4
noncomputable def odds (i : ℕ) : ℝ := 1 + 1/(i+1:ℝ)
noncomputable def weight (s : Ks) := odds k ^ words k * (odds k)⁻¹ ^ (ones s).card

theorem odds_pos : 0 < odds k := by unfold odds; positivity
theorem weight_nonneg (s : Ks) : 0 ≤ weight k s := by
  unfold weight
  have := odds_pos k
  positivity

theorem short (s : Ks) (h : (ones s).card < words k) : 1 ≤ weight k s := by
  rw [weight,inv_pow,← div_eq_mul_inv,one_le_div (pow_pos (odds_pos k) _)]
  exact pow_le_pow_right₀ (by unfold odds; simp; positivity) h.le

theorem weight_mean :
    (𝔼 s, weight k s) = odds k ^ words k * ((1 + (odds k)⁻¹)/2)^N := by
  let f := fun (_ : Fin N) (b : Bool) ↦ if b then (odds k)⁻¹ else 1
  have he (s : Ks) : (odds k)⁻¹^(ones s).card = ∏ i, f i (s i) := by
    simp only [f,← Finset.prod_filter,Finset.prod_const,ones]
  have hi (i : Fin N) : (𝔼 a, f i a) = (1 + (odds k)⁻¹)/2 := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
    simp [f,add_comm]
  simp only [weight,he,← Finset.mul_expect,NativeDouble.prod_mean f,
    hi,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

end

/-! ## An exponential bound near the mean number of set bits -/

section

variable (k : ℕ)
local notation "N" => dimension k

local notation "Hfee" => (1/2:ℝ)^k

local notation "κ" => k+1

theorem exponent :
    (words k : ℝ) * (1/(k+1:ℝ)) + (N:ℝ)*(-(1/(2*((k:ℝ)+2)))) ≤ (k:ℝ)*(-1) := by
  have h : (κ)^4 ≤ (κ)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [words,dim_formula,Nat.cast_sub h]
  push_cast
  field_simp
  nlinarith only [show (0:ℝ) ≤ k by positivity,show (0:ℝ) ≤ (k:ℝ)^2 by positivity,
    show (0:ℝ) ≤ (k:ℝ)^3 by positivity,show (0:ℝ) ≤ (k:ℝ)^4 by positivity]

theorem bound : (𝔼 s, weight k s) ≤ Hfee := by
  have ha : odds k ≤ Real.exp (1/(k+1:ℝ)) := by
    unfold odds
    linarith [Real.add_one_le_exp (1/(k+1:ℝ))]
  have ht : (1 + (odds k)⁻¹)/2 ≤ Real.exp (-(1/(2*((k:ℝ)+2)))) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    unfold odds
    field_simp
    linarith
  have hp := odds_pos k
  rw [weight_mean]
  calc
    _ ≤ Real.exp (1/(k+1:ℝ))^words k * Real.exp (-(1/(2*((k:ℝ)+2))))^N :=
      mul_le_mul (pow_le_pow_left₀ hp.le ha _) (pow_le_pow_left₀ (by positivity) ht _)
        (by positivity) (by positivity)
    _ ≤ Real.exp (-1)^k := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_nat_mul,Real.exp_le_exp]
      exact exponent k
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      rw [Real.exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])

end

end FormalProof4FHE.LWE.GSWOneCircular.WordBudget
