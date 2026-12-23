import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutQuarterShared

/-! # Cost of retaining all rows incident to prescribed vertices -/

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




namespace Quarter

local notation "Rows" => ShortRows k D
local notation "Tape" => Edge k → Bool × Bool
local notation "Pattern" => Edge k → Bool
local notation "Vertices" => Finset (Fin N)
local notation "Edges" => Finset (Edge k)

theorem vertex_mass (B : Vertices) :
    (𝔼 w : Secret k, flag (∀ i ∈ B, w i = true)) = (1/2:ℝ)^B.card := by
  let F := fun i : Fin N ↦ fun a : Bool ↦ if i ∈ B then flag (a = true) else 1
  have hx (w : Secret k) : flag (∀ i ∈ B, w i = true) = ∏ i, F i (w i) := by
    by_cases h : ∀ i ∈ B, w i = true
    · rw [flag,ite_eq_left h]
      symm
      apply Finset.prod_eq_one
      intro i _
      by_cases hi' : i ∈ B
      · simp [F,hi',h i hi',flag]
      simp [F,hi']
    rw [flag,ite_eq_right h]
    push Not at h
    obtain ⟨i,hi',he⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [F,hi',he,flag])).symm
  have ha (i : Fin N) : (𝔼 a, F i a) = if i ∈ B then (1/2:ℝ) else 1 := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,Fintype.card_bool]
    by_cases hi' : i ∈ B <;> norm_num [F,hi',flag]
  simp only [hx,independent_factors F,ha,← Finset.prod_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.prod_const]

def covers (B : Vertices) (K : Edges) :=
  ∀ j ∈ K, j.val.1 ∈ B ∨ j.val.2 ∈ B

theorem cover_mass (B : Vertices) (K : Edges) (hc : covers k B K) :
    (1/2:ℝ)^B.card ≤ mass k K := by
  rw [← vertex_mass,mass]
  apply Finset.expect_le_expect
  intro w _
  by_cases h : ∀ i ∈ B, w i = true
  · have hw : clean k K w := by
      intro j hj
      exact (hc j hj).imp (h _) (h _)
    rw [flag,ite_eq_left h,flag,ite_eq_left hw]
  rw [flag,ite_eq_right h]
  unfold flag
  split <;> norm_num

end Quarter

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
