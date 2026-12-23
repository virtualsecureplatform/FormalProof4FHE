import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutParityRankCompare

/-! # Binary matrix membership agrees with parity span membership -/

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

open ProbeSpan (form plus)

def digit (b : Bool) : Bin := if b then 1 else 0

theorem binary_dot {I : Type} (S : Finset I) (x y : I → Bool) :
    digit (ProbeSpan.dot S x y) = ∑ i ∈ S, digit (y i) * digit (x i) := by
  have he : ∀ a b c : Bool, digit ((a && b) ^^ c) = digit b * digit a + digit c := by decide
  induction S using Finset.induction_on with
  | empty => simp [ProbeSpan.dot,digit]
  | @insert i S' hi ih =>
    rw [ProbeSpan.dot_insert S' i hi,Finset.sum_insert hi,he,ih]

theorem binary_member (A : Mat) (F : Fin m → Secret k)
    (h : ∀ i j, A i j = digit (F j i)) (y : Secret k) :
    inSpace k A 0 (encodeBits k y) = ProbeSpan.member F y := by
  have he (c : Prediction.Bits m) :
      A *ᵥ (fun i ↦ digit (c i)) = encodeBits k (ProbeSpan.encode F c) := by
    funext i
    change (∑ j, A i j * digit (c j)) =
      digit (ProbeSpan.dot Finset.univ c (fun j ↦ F j i))
    simp only [h,binary_dot]
  apply Bool.eq_iff_iff.mpr
  rw [space_iff,sub_zero]
  simp only [ProbeSpan.member,decide_eq_true_eq]
  constructor
  · rintro ⟨x,hx⟩
    let c := fun i ↦ Eigen.flag (x i)
    have hb : ∀ z : Bin, digit (Eigen.flag z) = z := by decide
    have hc : (fun i ↦ digit (c i)) = x := funext fun i ↦ hb (x i)
    refine ⟨c,(encodeBits k).injective ?_⟩
    rw [← he,hc,hx]
  rintro ⟨c,rfl⟩
  exact ⟨_,he c⟩

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
