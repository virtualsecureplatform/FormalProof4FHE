import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRectangleOptimizer

/-! # A sufficient condition using paired perturbations -/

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

namespace Rectangle

open Blur.Binary.Paired
local notation "Index" => Fin N × Fin N
local notation "Random" => Coin w₀
local notation "Tape" => (Index) → Random
local notation "Offset" => Edge k → Z
local notation "Mask" => Fin N → Z

local notation "Cells" => Finset (Index)
local notation "MatrixZ" => (Index) → Z

def Sparse : Prop :=
  ∀ J : Polynomial ℕ, ∀ᶠ i in atTop,
    ∀ (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
      Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
      SliceScore.densityLoss i f < 1/4 →
      ∃ (p : Pairing i) (L : Finset (Fin (dimension i) × Fin (dimension i))), ∀ S ⊆ L,
        1/2 ≤ progress i p f (coarseUnit i) (rootRadius i) S 0 →
        sensitive i p f (coarseUnit i) (rootRadius i) L S →
        ∃ B ⊆ p.left, 4 * Amplify.dim i ≤ B.card ∧ B ×ˢ B ⊆ S

attribute [local irreducible] SliceScore.densityLoss density genuineReject progress in
theorem circular_of_sparse (hl : Hard dimension) (hs : Sparse) : Circular := by
  apply circular_of_weak_density hl
  intro J
  obtain ⟨ε,hε,h⟩ := upper hl J
  refine ⟨4,?_⟩
  filter_upwards [h,hs J,eventually_small (scaled 4 hε)] with i hw hh he
  intro f hf
  simp only [Polynomial.eval_ofNat,Nat.cast_ofNat] at he ⊢
  rw [← SliceScore.densityLoss]
  by_contra! hn
  obtain ⟨p,L,ha⟩ := hh f hf (by linarith only [hn])
  obtain ⟨S,hS,hz,hj⟩ := maximize i p f (coarseUnit i) (rootRadius i) L
  have hd : 0 ≤ density f := by
    unfold density
    apply Finset.expect_nonneg
    intro X _
    unfold flag
    split <;> norm_num
  unfold SliceScore.densityLoss at hn
  have ht : 1/2 ≤ progress i p f (coarseUnit i) (rootRadius i) S 0 := by linarith
  obtain ⟨B,hB,hc,hsub⟩ := ha S hS ht (hj ht)
  have hb : progress i p f (coarseUnit i) (rootRadius i) S 0 ≤ density f + ε i := by
    rw [decompose i p f _ _ B hB S hsub]
    apply Finset.expect_le Finset.univ_nonempty
    intro x _
    simpa only [ideal,Finset.expect_const Finset.univ_nonempty] using
      hw (sub i p B hB) (shift i p (retain i (S \ (B ×ˢ B)) (draw i x)))
        (fun _ ↦ f) hc (fun _ ↦ hf)
  linarith

end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
