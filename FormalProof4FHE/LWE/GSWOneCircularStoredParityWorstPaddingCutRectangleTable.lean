import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRectangleProduct

/-! # Joint affine table for any fixed background shift -/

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

variable (p a : Pairing k)

omit [NeZero u] in
theorem model (hl : a.left ⊆ p.left) (he : a.next = p.next)
    (v : Secret k) (hv : Fiber.mixed k a v) (r : Tape) (c : Offset) :
    ∃ Y : Rows, ∀ s (X : PairRows),
      let t := Fiber.orient k a v s
      upperTranslate k X (shift k p (draw k (rotateTape k t r)) + c) =
        respond k (fun _ ↦ Y) t (deletePair k t X) := by
  choose Y hy using represented k p a hl he v hv r
  refine ⟨fun l ↦ ((Y l).1,(Y l).2 + c l),?_⟩
  intro s X
  refine Prod.ext rfl ?_
  funext l
  refine Prod.ext rfl ?_
  have hh := hy l s
  dsimp only at hh
  simp only [upperTranslate,respond,planValue,deletePair,Pi.add_apply]
  rw [show (Y l).2 + c l - dotProduct (binaryEmbed (Fiber.orient k a v s)) (Y l).1 =
    (Y l).2 - dotProduct (binaryEmbed (Fiber.orient k a v s)) (Y l).1 + c l by abel,← hh]
  abel

end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
