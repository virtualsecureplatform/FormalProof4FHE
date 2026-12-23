import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutImageCounting

/-! # An efficient affine image test using the generalized inverse over the binary field -/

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

local notation "Delta" => Edge k → Z
local notation "Input" => Secret k → (Tr) → ℝ
local notation "Bin" => ZMod 2
local notation "Word" => Fin N → Bin
local notation "Mat" => Matrix (Fin N) (Fin m) (ZMod 2)
namespace Blur


def membershipCost (r c a : ℕ) :=
  let u := r*c*a+r*c*Eigen.invCost r c
  let v := r*(u+(0+a+1)+1+1)
  r*((c*(a+v+1+1)+(0+a+1)+1)+1)

theorem space_build (C : Secret k ↪ (Word)) (A : (Tr) → Mat) (b : (Tr) → Word)
    (ha : Eigen.Entries (Src) A n) (hb : ∀ j, Eigen.Bit (Src) (fun X ↦ b X j) n)
    (s : Secret k) :
    Builds (Src) {spaceTest k C A b s} (membershipCost N m n) := by
  let y := fun X ↦ C s - b X
  have hy (j : Fin N) : Eigen.Bit (Src) (fun X ↦ y X j) (0+n+1) :=
    Eigen.bit_op (Eigen.bit_const _ (C s j)) (hb j) (· - ·)
  have hu := Eigen.inverse_entries ha
  have hv := Eigen.entries_vec hu hy
  have hw := Eigen.entries_vec ha hv
  simp only [Fintype.card_fin] at hw
  have eq (a b : Bin) : decide (a = b) = decide (Eigen.flag a = Eigen.flag b) := by
    revert a b
    decide
  have ht := IntervalCover.Circuit.Gates.Validation.every (fun j X ↦
    (A X *ᵥ (Eigen.inverseFor (A X) *ᵥ y X)) j = y X j)
    (fun j ↦ by
      simp only [eq]
      exact combine (hw j) (hy j) (fun x y ↦ decide (x = y)))
  rw [Fintype.card_fin] at ht
  have he : spaceTest k C A b s = fun X ↦ @decide (∀ i,
      (A X *ᵥ (Eigen.inverseFor (A X) *ᵥ y X)) i = y X i) Fintype.decidableForallFintype := by
    funext X
    exact decide_eq_decide.mpr Iff.rfl
  rw [he]
  exact ht

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
