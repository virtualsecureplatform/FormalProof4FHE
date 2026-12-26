import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutGeometricSensitive

/-! # Sufficient local condition for the original fresh game -/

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




namespace Geometric

open Quarter (clique)
local notation "Rows" => ShortRows k D
local notation "w₀" => (width k - cutoff k)
local notation "Vertices" => Finset (Fin N)
local notation "Edges" => Finset (Edge k)
local notation "Random" => Coin w₀
local notation "Tape" => Edge k → Random
local notation "Offset" => Edge k → Z


def Sparse : Prop :=
  ∀ J : Polynomial ℕ, ∃ R : Polynomial ℕ, ∀ᶠ i in atTop,
    ∀ (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
      Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
      4 * (((R.eval i : ℕ):ℝ)+1) * SliceScore.densityLoss i f < 1 →
      ∃ L : Finset (Edge i), ∀ S ⊆ L,
      1/2 ≤ rate i f (coarseUnit i) (rootRadius i) S 0 →
      sensitive i f (coarseUnit i) (rootRadius i) L S →
      ∃ U : Finset (Fin (dimension i)), U.card = Amplify.dim i ∧
        1 ≤ (((R.eval i : ℕ):ℝ)+1) * Quarter.mass i (clique i U \ S)

private theorem close {r a y e z : ℝ}
    (hr : 1 ≤ r) (ha : 0 ≤ a) (hy : 0 ≤ y) (he : 4*r*e < 1)
    (hh : 4*r*(a+y) < 1) (hz : 3/4 ≤ a + z)
    (h : 1/2 ≤ z → ∃ m, 1 ≤ r*m ∧ m*z ≤ y+e) : False := by
  have hx := mul_le_mul_of_nonneg_right hr (add_nonneg ha hy)
  have ht : 1/2 ≤ z := by linarith
  obtain ⟨m,hm,hb⟩ := h ht
  have hp := mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ r)
  have hq := mul_le_mul_of_nonneg_right hm (by linarith : 0 ≤ z)
  have hn := mul_nonneg (by linarith : 0 ≤ r) ha
  linarith

attribute [local irreducible] rate genuineReject density Quarter.mass

theorem circular_of_sparse (hl : Hard dimension) (hs : Sparse) : Circular := by
  apply circular_of_weak_density hl
  intro J
  obtain ⟨R,hR⟩ := hs J
  obtain ⟨ε,hε,h⟩ := weighted hl J
  refine ⟨4*(R+1),?_⟩
  filter_upwards [hR,h,eventually_small (scaled (4*(R+1)) hε)] with i hi' hw he
  intro f hf
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_ofNat,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at he ⊢
  by_contra! hn
  obtain ⟨L,ha⟩ := hi' f hf hn
  obtain ⟨S,hs',hz,hj⟩ := maximize i f (coarseUnit i) (rootRadius i) L
  refine close (by simp) ?_ ?_ he hn hz ?_
  · unfold genuineReject
    apply Finset.expect_nonneg
    intro A _
    apply Finset.expect_nonneg
    intro s _
    apply Finset.expect_nonneg
    intro x _
    unfold flag
    split <;> norm_num
  · unfold density
    apply Finset.expect_nonneg
    intro X _
    unfold flag
    split <;> norm_num
  intro ht
  obtain ⟨U,hu,hm⟩ := ha S hs' ht (hj ht)
  exact ⟨_,hm,hw U S f hu hf⟩


end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
