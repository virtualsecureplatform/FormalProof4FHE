import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRectangleCriterion

/-! # Consequences of failure of circular security under binary LWE -/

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

theorem obstruction (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∃ᶠ i in atTop,
      ∃ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) ∧
        SliceScore.densityLoss i f < 1/4 ∧
        ∀ (p : Pairing i) (L : Finset (Fin (dimension i) × Fin (dimension i))), ∃ S ⊆ L,
          1/2 ≤ progress i p f (coarseUnit i) (rootRadius i) S 0 ∧
          sensitive i p f (coarseUnit i) (rootRadius i) L S ∧
          ∀ B ⊆ p.left, 4 * Amplify.dim i ≤ B.card → ¬ B ×ˢ B ⊆ S := by
  have hh : ¬Sparse := fun hs ↦ hn (circular_of_sparse hl hs)
  unfold Sparse at hh
  push Not at hh
  exact hh

variable (p : Pairing k) (f : ShortRows k u × ShortRows k (radixSize k) → Bool) (d b : ℕ)

theorem witness (L S : Cells) (h : sensitive k p f d b L S)
    (j : Index) (hj : j ∈ L) (hs : j ∉ S) :
    ∃ t : ℕ, t < limit L.card ∧ ∃ r : Tape,
      let c := shift k p (retain k S (draw k r)) + pulse k p j t
      1 / (limit L.card : ℝ) < value k f d b c - value k f d b (c + pulse k p j 1) := by
  obtain ⟨t,ht,_,hd⟩ := h j hj hs
  refine ⟨t,ht,?_⟩
  simp only [curve,progress,pulse_add,← add_assoc,← Finset.expect_sub_distrib] at hd
  by_contra! hn
  exact (not_le.mpr hd) (Finset.expect_le Finset.univ_nonempty fun r _ ↦ le_of_not_gt (hn r))

end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
