import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRectangleLayout

/-! # One common geometric offset for both orders of a pair -/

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

def rotateTape (s : Secret k) (r : Tape) : Tape :=
  fun ij ↦ adjust k (s ij.1) (s ij.2) (r ij)

theorem injective (s : Secret k) : Function.Injective (rotateTape k s) := by
  intro x y h
  funext j
  exact adjust_inj k (s j.1) (s j.2) (congrFun h j)

def scalar (r : Tape) (i j : Fin N) :=
  if i = j then (0:Z) else offset k (r (min i j,max i j))

theorem symm (r : Tape) (i j : Fin N) : scalar k r i j = scalar k r j i := by
  unfold scalar
  rw [min_comm i j,max_comm i j]
  by_cases h : i = j
  · subst j; rfl
  simp [h,Ne.symm h]

theorem ordered (r : Tape) (i j : Fin N) (h : i < j) :
    ∃ c x y : Z, ∀ s, bit k s i * bit k s j + scalar k (rotateTape k s r) i j =
      c + bit k s i * x + bit k s j * y := by
  let z := r (i,j)
  refine ⟨offset k z,slope k z z.1,slope k z (!z.1),fun s ↦ ?_⟩
  simp only [scalar,ite_eq_right h.ne,min_eq_left h.le,max_eq_right h.le,rotateTape]
  exact corner k (s i) (s j) z

theorem plane (r : Tape) (i j : Fin N) :
    ∃ c x y : Z, ∀ s, bit k s i * bit k s j + scalar k (rotateTape k s r) i j =
      c + bit k s i * x + bit k s j * y := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact ordered k r i j h
  · refine ⟨0,1,0,fun s ↦ ?_⟩
    cases ht : s i <;> simp [bit,binaryEmbed,ht,scalar]
  obtain ⟨c,x,y,he⟩ := ordered k r j i h
  refine ⟨c,y,x,fun s ↦ ?_⟩
  rw [symm,mul_comm (bit k s i),he,add_right_comm]

end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
