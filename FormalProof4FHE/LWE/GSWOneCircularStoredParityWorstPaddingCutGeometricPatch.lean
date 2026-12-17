import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutGeometricComparison

/-! # Combining additive noise and shared corner errors on different rows -/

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

def pair (w : Secret k) (j : Edge k) := (w j.val.1,w j.val.2)

theorem pair_flip (s w : Secret k) :
    pair k (Blur.Binary.flip k s w) = Quarter.coins k (pair k w) s := rfl

def patch (S : Edges) (X Y : PairRows) : PairRows :=
  (X.1,fun j ↦ if j ∈ S then X.2 j else Y.2 j)

noncomputable def joined (U : Vertices) (S : Edges) (w : Secret k) (r : Tape) (t : Secret k) : Rows :=
  fun j ↦ if j ∈ S then table k ∅ S 0 r t j
    else Quarter.rowTable k U (fun _ ↦ false) (pair k w) (clique k U) t j

noncomputable def both (U : Vertices) (S : Edges) (w : Secret k) (r : Tape) (s : Secret k) (X : PairRows) :=
  patch k S (upperTranslate k X (noise k S 0 r))
    (Quarter.move k s (Quarter.sample k (clique k U) (fun _ ↦ false) (pair k w)) X)

omit [NeZero u] in
theorem simulate (U : Vertices) (S : Edges) (w : Secret k) (r : Tape)
    (s : Secret k) (X : PairRows) :
    both k U S (Blur.Binary.flip k s w) (coins k s r) s X =
      respond k (fun _ ↦ joined k U S w r (maskOff k U s)) s (deletePair k s X) := by
  have he : clique k ∅ ⊆ S := by
    intro j hj
    simp [clique,insidePair] at hj
  unfold both
  rw [pair_flip,affine k ∅ S he,Quarter.affine k U _ _ _ (Finset.Subset.refl _)]
  refine Prod.ext rfl ?_
  funext j
  by_cases hj : j ∈ S
  · simp only [patch,respond,planValue,joined,ite_eq_left hj]
    simp only [table,ite_eq_left hj]
  simp only [patch,respond,planValue,joined,ite_eq_right hj]

end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
