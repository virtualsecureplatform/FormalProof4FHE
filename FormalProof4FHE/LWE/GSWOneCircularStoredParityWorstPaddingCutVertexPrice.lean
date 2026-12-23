import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutVertexGuess

/-! # A moment bound for visible changes with a shared vertex guess -/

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


def lowerStep (s : Secret k) (j : Edge k) (x : T) : T :=
  if s j.val.1 = s j.val.2 then x - embedDigit k 1 else x

def exposed (R : Observation k) (s : Secret k) (j : Edge k) (x : T) :=
  (layerIndex k s).val ≠ 0 ∧ ¬R j (lowerStep k s j x) (lowerStep k s j x + embedDigit k 1)

noncomputable def vertexFactor (R : Observation k) (s : Secret k) (j : Edge k) (x : T) : ℝ :=
  if exposed k R s j x then 2 else 1

theorem hidden_step (R : Observation k) (hr : regularObservation k R) (s : Secret k)
    (j : Edge k) (x : T) (hs : (layerIndex k s).val ≠ 0) (h : ¬exposed k R s j x) :
    R j x (x + embedDigit k (vertexStep k s j)) := by
  have ht : R j (lowerStep k s j x) (lowerStep k s j x + embedDigit k 1) :=
    Classical.byContradiction fun hn ↦ h ⟨hs,hn⟩
  by_cases he : s j.val.1 = s j.val.2
  · simp only [lowerStep,he,ite_true,sub_add_cancel] at ht
    simpa only [vertexStep,he,ite_true,map_neg,← sub_eq_add_neg] using hr.2 j _ _ ht
  simpa only [vertexStep,lowerStep,he,ite_false] using ht

theorem factor_mean (R : Observation k) (s : Secret k) (j : Edge k) (e : T) :
    (𝔼 a : Fin N → T, vertexFactor k R s j (dotProduct (binaryEmbed s) a + e)) ≤
      Real.exp (boundaryMass k R j) := by
  refine le_trans ?_ (Real.add_one_le_exp _)
  by_cases hs : (layerIndex k s).val = 0
  · have hn : 0 ≤ boundaryMass k R j := by
      apply Finset.expect_nonneg
      intro x _
      unfold flag
      split <;> norm_num
    simpa [vertexFactor,exposed,hs] using hn
  obtain ⟨i,hi'⟩ : ∃ i, s i = true := by
    by_contra! h
    exact hs (by simp [layerIndex,weightSum,h])
  rw [row_uniform_at_one k s i hi' e (vertexFactor k R s j)]
  have he : (𝔼 x, vertexFactor k R s j x) = 𝔼 x, visibility k R j x := by
    let d : T := if s j.val.1 = s j.val.2 then embedDigit k 1 else 0
    apply Fintype.expect_equiv (Equiv.subRight d)
    intro x
    change _ = visibility k R j (x-d)
    have hx : x-d = lowerStep k s j x := by unfold lowerStep d; split <;> simp
    rw [hx]
    unfold vertexFactor exposed visibility
    split_ifs <;> grind
  rw [he]
  unfold boundaryMass
  conv_rhs => rhs; rw [← Finset.expect_const (Finset.univ_nonempty (α := T)) (1:ℝ)]
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro x _
  unfold visibility flag
  split_ifs <;> norm_num

noncomputable def vertexPrice (R : Observation k) (s : Secret k) (X : System k) :=
  ∏ j, vertexFactor k R s j (X j).2

theorem vertex_price_mean (R : Observation k) (s : Secret k) (e : NoiseT) :
    (𝔼 A, vertexPrice k R s (equations k A s e)) ≤ Real.exp (∑ j, boundaryMass k R j) := by
  let f (j : Edge k) (a : Fin N → T) := vertexFactor k R s j
    (dotProduct (binaryEmbed s) a + embedDigit k (productBit k s j) + e j)
  refine (independent_factors f).le.trans ?_
  rw [Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro j _
    apply Finset.expect_nonneg
    intro a _
    unfold f vertexFactor
    split <;> norm_num
  intro j _
  simpa only [f,add_assoc] using factor_mean k R s j (embedDigit k (productBit k s j) + e j)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
