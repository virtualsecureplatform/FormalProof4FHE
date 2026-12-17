import FormalProof4FHE.LWE.GSWOneCircularMaskCellBalance
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointFamily

/-! # An exponential bound for agreement on independent binary coordinates -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)


local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k


open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)


def hitCount (P : Finset (Fin N)) (s y : Secret k) : ℕ :=
  ∑ i ∈ P, if s i = y i then 1 else 0

noncomputable def hitSign (a b : Bool) : ℝ := if a = b then 1 else -1

theorem hit_sum (P : Finset (Fin N)) (s y : Secret k) :
    ∑ i ∈ P, hitSign (s i) (y i) = 2 * (hitCount k P s y : ℝ) - P.card := by
  have h (a b : Bool) : hitSign a b = 2 * ((if a = b then 1 else 0 : ℕ):ℝ) - 1 := by
    cases a <;> cases b <;> norm_num [hitSign]
  simp only [h,hitCount,Nat.cast_sum,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul,mul_one]

theorem hit_mgf (P : Finset (Fin N)) (y : Secret k) (z : ℝ) :
    (𝔼 s : Secret k, Real.exp (z * (2 * (hitCount k P s y : ℝ) - P.card))) ≤
      Real.exp (P.card * (z^2/2)) := by
  let F := fun i : Fin N ↦ fun a ↦ if i ∈ P then Real.exp (z * hitSign a (y i)) else 1
  have hx (s : Secret k) : Real.exp (z * (2 * (hitCount k P s y : ℝ) - P.card)) =
      ∏ i, F i (s i) := by
    rw [← hit_sum,Finset.mul_sum,Real.exp_sum]
    simp only [F,← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  have ha (i : Fin N) : (𝔼 a, F i a) = if i ∈ P then Real.cosh z else 1 := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,Fintype.card_bool]
    by_cases hi' : i ∈ P <;> cases h : y i <;>
      simp [F,hi',hitSign,h,Real.cosh_eq]
    ring
  simp only [hx,independent_factors F,ha,← Finset.prod_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.prod_const,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.cosh_pos z).le (Real.cosh_le_exp_half_sq z) _

def rareThreshold (m t : ℕ) :=
  0 < m ∧ m ≤ 2*t ∧ 2*m*(k+1) ≤ (2*t-m)^2

theorem hit_tail (P : Finset (Fin N)) (y : Secret k) (t : ℕ) (ht : rareThreshold k P.card t) :
    (𝔼 s : Secret k, flag (t ≤ hitCount k P s y)) ≤ Real.exp (-(k+1:ℝ)) := by
  obtain ⟨hm,hb,hh⟩ := ht
  let b : ℝ := 2*(t:ℝ) - P.card
  have hp : (0:ℝ) < P.card := by exact_mod_cast hm
  have hb' : 0 ≤ b := sub_nonneg.mpr (by exact_mod_cast hb)
  have hh' : 2*(P.card:ℝ)*(k+1) ≤ b^2 := by
    unfold b
    have h : (2:ℝ)*P.card*(k+1) ≤ (↑(2*t-P.card) : ℝ)^2 := by exact_mod_cast hh
    rw [Nat.cast_sub hb] at h
    push_cast at h
    exact h
  let z := b / P.card
  have hz : 0 ≤ z := by unfold z; positivity
  apply le_of_mul_le_mul_right _ (Real.exp_pos (z*b))
  rw [Finset.expect_mul,← Real.exp_add]
  refine le_trans ?_ ((hit_mgf k P y z).trans ?_)
  · apply Finset.expect_le_expect
    intro s _
    unfold flag
    split
    · rename_i h
      rw [one_mul,Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num)) le_rfl) hz
    rw [zero_mul]
    exact (Real.exp_pos _).le
  rw [Real.exp_le_exp]
  unfold z
  field_simp
  nlinarith only [hh']

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
