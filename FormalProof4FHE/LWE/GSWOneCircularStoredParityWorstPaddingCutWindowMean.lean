import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutWindowPrice

/-! # Bounding the expected cost of all visible changes -/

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


noncomputable def boundaryMass (R : Observation k) (j : Edge k) :=
  𝔼 x : T, flag (¬ R j x (x + embedDigit k 1))

theorem row_uniform_at_one (s : Secret k) (i : Fin N) (hi' : s i = true)
    (e : T) (f : T → ℝ) :
    (𝔼 a : Fin N → T, f (dotProduct (binaryEmbed s) a + e)) = 𝔼 x, f x := by
  have ht (u : T) : (𝔼 a : Fin N → T, f (dotProduct (binaryEmbed s) a + e)) =
      𝔼 a : Fin N → T, f (dotProduct (binaryEmbed s) a + e + u) := by
    symm
    apply Fintype.expect_equiv (Equiv.addRight (Pi.single i u))
    intro a
    simp only [Equiv.coe_addRight,dotProduct_add,dotProduct_single,binaryEmbed,hi',
      ite_true,one_mul,add_right_comm]
  conv_lhs => rw [← Finset.expect_const (Finset.univ_nonempty (α := T))
    (𝔼 a : Fin N → T, f (dotProduct (binaryEmbed s) a + e))]
  apply Eq.trans (Finset.expect_congr rfl (fun u _ ↦ ht u))
  rw [Finset.expect_comm]
  conv_rhs => rw [← Finset.expect_const (Finset.univ_nonempty (α := Fin N → T)) (𝔼 x, f x)]
  apply Finset.expect_congr rfl
  intro a _
  exact Fintype.expect_equiv (Equiv.addLeft (dotProduct (binaryEmbed s) a + e)) _ f (fun _ ↦ rfl)

theorem price_row_bound (R : Observation k) (s : Secret k) (j : Edge k) (e : T) :
    (𝔼 a : Fin N → T, rowPrice k R s j (dotProduct (binaryEmbed s) a + e)) ≤
      Real.exp (boundaryMass k R j) := by
  refine le_trans ?_ (Real.add_one_le_exp _)
  cases hs : s j.val.1
  · have hn : 0 ≤ boundaryMass k R j := by
      apply Finset.expect_nonneg
      intro x _
      unfold flag
      split <;> norm_num
    simpa [rowPrice,hs] using hn
  rw [row_uniform_at_one k s j.val.1 hs e (rowPrice k R s j)]
  unfold boundaryMass
  conv_rhs => rhs; rw [← Finset.expect_const (Finset.univ_nonempty (α := T)) (1:ℝ)]
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro x _
  simp only [rowPrice,hs,ite_true,visibility,flag]
  split_ifs <;> norm_num

theorem price_nonneg (R : Observation k) (s : Secret k) (j : Edge k) (x : T) :
    0 ≤ rowPrice k R s j x := by
  unfold rowPrice visibility
  split_ifs <;> norm_num

theorem match_price_bound (R : Observation k) (s : Secret k) (e : NoiseT) :
    (𝔼 A, matchPrice k R s (unlabelledBody k s e A)) ≤
      Real.exp (∑ j, boundaryMass k R j) := by
  let f (j : Edge k) (a : Fin N → T) := rowPrice k R s j (dotProduct (binaryEmbed s) a + e j)
  refine (independent_factors f).le.trans ?_
  rw [Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro j _
    exact Finset.expect_nonneg (fun _ _ ↦ price_nonneg k _ _ _ _)
  exact fun j _ ↦ price_row_bound k R s j _

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
