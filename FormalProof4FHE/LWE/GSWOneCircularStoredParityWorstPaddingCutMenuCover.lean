import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurDigits

/-! # Covering genuine acceptance by finitely many affine responses -/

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
local notation "Vec" => Fin m → Z

namespace Blur


def Covers (a : Layout k m) (C : Finset (Vec)) (f : (PairRows) → Bool) :=
  ∀ (s : Secret k) X, f X = true →
    ∃ z ∈ C, f (move k a (secretOffset k a s + z) X) = true

theorem cover_mean (a : Layout k m) (C : Finset (Vec)) (f : (PairRows) → Bool)
    (hc : Covers k a C f) (s : Secret k) (d : ℕ) (e : Edge k → ℤ) :
    (𝔼 A : PairMasks, flag (f (coarseView k d A s e) = true)) ≤
      ∑ z ∈ C, 𝔼 A : PairMasks, flag (f (respond k (fun _ ↦ table k a z (maskOff k a.U s)) s
        (deletePair k s (coarseView k d A s e))) = true) := by
  have he (z : Vec) := actual_mean k a s z d e (fun X ↦ flag (f X = true))
  simp_rw [← he]
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_le_expect
  intro A _
  by_cases h : f (coarseView k d A s e) = true
  · obtain ⟨z,hz,ht⟩ := hc s _ h
    refine le_trans ?_ (Finset.single_le_sum (f := fun w ↦
      flag (f (move k a (secretOffset k a s + w) (coarseView k d A s e)) = true))
        (fun _ _ ↦ by unfold flag; split <;> norm_num) hz)
    rw [h,ht]
  simp only [flag,ite_eq_right h]
  exact Finset.sum_nonneg fun _ _ ↦ by split <;> norm_num

theorem cover_bound (a : Layout k m) (C : Finset (Vec)) (f : (PairRows) → Bool)
    (hc : Covers k a C f) (d b : ℕ) :
    1 - genuineReject k f d b ≤
      ∑ z ∈ C, outerCoarse k a.U (fun t _ ↦ table k a z t) (fun _ ↦ f) d b := by
  rw [← rotated_reject k f d b,add_sub_cancel_left,base_rotated]
  unfold outerCoarse
  simp_rw [Finset.expect_comm (Finset.univ : Finset (PairMasks)) (Finset.univ : Finset (Secret k)),
    Finset.expect_comm (Finset.univ : Finset (PairMasks)) (Finset.univ : Finset (Edge k → Fin (2*b+1)))]
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_le_expect
  intro s _
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_le_expect
  intro x _
  exact cover_mean k a C f hc s d (integerBox k b x)

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
