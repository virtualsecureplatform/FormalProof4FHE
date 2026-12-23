import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSliceScoreShift

/-! # Conditional orthogonality of centered responses for distinct binary secrets -/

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


local notation "High" => ShortMasks k D
local notation "Rows" => ShortRows k D
local notation "Vec" => Edge k → Z

namespace SliceScore

local notation "Profile" => Secret k → (Vec) → ℝ


def Centered (G : Profile) := ∀ t, (𝔼 w, G t w) = 0

noncomputable def total (G : Profile) (X : Rows) :=
  ∑ t : Secret k, G t (offset k t X)

theorem cross_zero (s t r : Secret k) (c : Vec) (G : Profile) (hg : Centered k G)
    (h : t ≠ r) :
    (𝔼 B, G t (offset k t (row k s c B)) * G r (offset k r (row k s c B))) = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  by_cases ht : s i = t i
  · have ha : s i ≠ r i := by rwa [ht]
    have hu := weighted_shift k s r c i ha (G r)
      (fun B ↦ G t (offset k t (row k s c B)))
      (fun B w ↦ congrArg (G t) (offset_still k s t c B i w ht))
    rw [hg r,zero_mul] at hu
    simpa only [mul_comm] using hu
  have hr : s i = r i := by
    cases hs : s i <;> cases h1 : t i <;> cases h2 : r i <;> simp_all
  rw [weighted_shift k s t c i ht (G t) (fun B ↦ G r (offset k r (row k s c B)))
    (fun B w ↦ congrArg (G r) (offset_still k s r c B i w hr)),hg t,zero_mul]

theorem slice_total (G : Profile) (hg : Centered k G) (s : Secret k) (c : Vec) :
    sliceMean k (total k G) s c = G s c := by
  unfold sliceMean total
  rw [Finset.expect_sum_comm,Finset.sum_eq_single s]
  · simp only [offset_self,Finset.expect_const Finset.univ_nonempty]
  · intro t _ ht
    rw [wrong_uniform k s t c ht.symm,hg]
  simp

theorem slice_diagonal (G : Profile) (hg : Centered k G) (s : Secret k) (c : Vec) :
    sliceMean k (fun X ↦ (total k G X)^2) s c =
      ∑ t : Secret k, 𝔼 B, (G t (offset k t (row k s c B)))^2 := by
  simp only [sliceMean,total,pow_two,Finset.sum_mul,Finset.mul_sum,Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_eq_single t]
  · intro r _ hr
    exact cross_zero k s r t c G hg hr
  simp

end SliceScore

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
