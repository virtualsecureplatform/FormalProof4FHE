import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPivotFraction

/-! # Controlling the remaining sum by its largest signed contribution -/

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

open Disclosure.Selective.Counts (ticket_embed share share_lower)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "BoxVec" => Fin (Fintype.card (Edge k)) → T

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {q : ℕ} [NeZero q]

variable {u : ℕ} [NeZero u]
local notation "PairMasks" => ShortMasks k u × ShortMasks k D
local notation "PairRows" => ShortRows k u × ShortRows k D

local notation "Tr" => ShortRows k (carryMod k) × ShortRows k D
local notation "Src" => carryWires k (carryMod k) (lowLength k) (upperLength k)



namespace Pivot

local notation "Ranking" => Edge k ≃ Fin (Fintype.card (Edge k))
variable (j : Edge k) (π : Edge k ≃ Fin (Fintype.card (Edge k)))


local notation "Tape" => Edge k → Z
variable (f : ShortRows k u × ShortRows k (radixSize k) → Bool) (d b : ℕ)

theorem tail_bound (U : Finset (Fin N)) (ho : LastBlock k π U) (B : ℝ)
    (h : ∀ r : Fin E₀, insidePair k U (π.symm r) → score k j π f d b r ≤ B) :
    tailScore k j π f d b (internalEdges k U).card ≤ ((internalEdges k U).card : ℝ) * B := by
  let m := (internalEdges k U).card
  have hm : m ≤ E₀ := Finset.card_le_univ _
  have ht : ∑ _n ∈ Finset.range m, B = (m : ℝ) * B := by simp
  refine le_trans ?_ ht.le
  apply Finset.sum_le_sum
  intro n hn
  have hh := Finset.mem_range.mp hn
  have he : E₀ - m + n < E₀ := by omega
  rw [dite_eq_left he]
  apply h
  rw [ho,Equiv.apply_symm_apply]
  exact Nat.le_add_right _ _

theorem suffix_small (U : Finset (Fin N)) (ho : LastBlock k π U) (c : ℕ)
    (hc : 8*c*U.card^2 ≤ E₀)
    (h : ∀ r : Fin E₀, insidePair k U (π.symm r) →
      score k j π f d b r ≤ c * stepTolerance k / (E₀ : ℝ)) :
    tailScore k j π f d b (internalEdges k U).card ≤ stepTolerance k / 8 := by
  have hp : 0 < E₀ := Fintype.card_pos_iff.mpr ⟨j⟩
  have hm : (8:ℝ)*c*((internalEdges k U).card : ℝ) ≤ (E₀ : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_left (8*c) (few k U)).trans hc
  refine (tail_bound k j π f d b U ho _ h).trans ?_
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_right hm
    (show 0 ≤ stepTolerance k by unfold stepTolerance; positivity)]

end Pivot

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
