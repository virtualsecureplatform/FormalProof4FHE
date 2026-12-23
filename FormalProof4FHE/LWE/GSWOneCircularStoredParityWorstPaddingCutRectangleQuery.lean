import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRectangleObstruction

/-! # A public query implementing two offsets selected by a hidden bit -/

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

def query (c v : Offset) (i : Fin N) (a : Bool) : Rows :=
  fun l ↦ if a then (Pi.single i (v l), c l + v l) else (Pi.single i (-(v l)), c l)

omit [NeZero u] in
theorem simulate (Y : Rows) (s : Secret k) (A : PairMasks) (e : Edge k → ℤ) (d : ℕ) :
    respond k (fun _ ↦ Y) s (coarseView k d (planShift k (fun _ ↦ Y) s e A) s e) =
      changeUpper k (fun _ ↦ Y) (coarseView k d A s e) := by
  apply Prod.ext
  · rfl
  funext j
  apply Prod.ext
  · rfl
  have hh : (planShift k (fun _ ↦ Y) s e A).2 j = A.2 j + (Y j).1 := rfl
  simp only [respond,changeUpper,coarseView,hh,planValue,Int.cast_add,plain_sum_dot,dotProduct_add,
    show (planShift k (fun _ ↦ Y) s e A).1 = A.1 from rfl]
  abel

omit [NeZero u] in
theorem answer (c v : Offset) (i : Fin N) (a : Bool) (s : Secret k) (X : PairRows) :
    respond k (fun _ ↦ query k c v i a) s X =
      upperTranslate k X (if s i = a then c else c + v) := by
  apply Prod.ext
  · rfl
  funext j
  cases a <;> cases h : s i <;>
    simp [respond,upperTranslate,planValue,query,binaryEmbed,dotProduct_single,h]

end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
