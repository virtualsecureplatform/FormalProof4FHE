import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSliceScoreRows

/-! # Uniform offsets from a coordinate where two secrets differ -/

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


def perturb (s : Secret k) (i : Fin N) (w : Vec) :=
  column k i (if s i then w else -w)

theorem offset_move (s t : Secret k) (c : Vec) (B : High) (i : Fin N) (w : Vec)
    (h : s i ≠ t i) :
    offset k t (row k s c (B + perturb k s i w)) = offset k t (row k s c B) + w := by
  rw [perturb,offset_column]
  cases hs : s i <;> cases ht : t i <;> simp_all

theorem offset_still (s t : Secret k) (c : Vec) (B : High) (i : Fin N) (w : Vec)
    (h : s i = t i) :
    offset k t (row k s c (B + perturb k s i w)) = offset k t (row k s c B) := by
  rw [perturb,offset_column,h,add_sub_cancel_right]

theorem weighted_shift (s t : Secret k) (c : Vec) (i : Fin N) (h : s i ≠ t i)
    (g : (Vec) → ℝ) (W : (High) → ℝ)
    (hw : ∀ B w, W (B + perturb k s i w) = W B) :
    (𝔼 B, g (offset k t (row k s c B)) * W B) = (𝔼 w, g w) * (𝔼 B, W B) := by
  have ht (w : Vec) : (𝔼 B, g (offset k t (row k s c B) + w) * W B) =
      𝔼 B, g (offset k t (row k s c B)) * W B := by
    apply Fintype.expect_equiv (Equiv.addRight (perturb k s i w))
    intro B
    simp only [show Equiv.addRight (perturb k s i w) B = B + perturb k s i w from rfl,
      offset_move k s t c B i w h,hw]
  calc
    _ = 𝔼 w, 𝔼 B, g (offset k t (row k s c B) + w) * W B := by
      simp_rw [ht]
      rw [Finset.expect_const Finset.univ_nonempty]
    _ = _ := by
      rw [Finset.expect_comm,Finset.mul_expect]
      apply Finset.expect_congr rfl
      intro B _
      rw [← Finset.expect_mul]
      exact congrArg (· * W B) (Fintype.expect_equiv
        (Equiv.addLeft (offset k t (row k s c B))) _ _ (fun _ ↦ rfl))

theorem wrong_uniform (s t : Secret k) (c : Vec) (h : s ≠ t) (g : (Vec) → ℝ) :
    (𝔼 B, g (offset k t (row k s c B))) = 𝔼 w, g w := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  simpa only [Finset.expect_const Finset.univ_nonempty,mul_one] using
    weighted_shift k s t c i hi g (fun _ ↦ 1) (fun _ _ ↦ rfl)

end SliceScore

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
