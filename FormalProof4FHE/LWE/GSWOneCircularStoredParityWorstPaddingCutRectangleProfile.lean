import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRectangleFiber

/-! # Exposing the exterior and every pair sum -/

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

variable (p : Pairing k)

def countBit (b : Bool) : ℕ := if b then 1 else 0

def profile (s : Secret k) (i : Fin N) : ℕ :=
  if i ∈ p.left then countBit (s i) + countBit (s (p.next i))
  else if i ∈ p.right then 0 else countBit (s i)

theorem invariant (a : Pairing k) (hl : a.left ⊆ p.left) (he : a.next = p.next)
    (v : Secret k) (hv : Fiber.mixed k a v) (s t : Secret k) :
    profile k p (Fiber.orient k a v s) = profile k p (Fiber.orient k a v t) := by
  have hr : a.right ⊆ p.right := by
    intro x hx
    obtain ⟨i,rfl⟩ := a.next.surjective x
    rw [he]
    exact (p.link i).mpr (hl ((a.link i).mp hx))
  funext i
  unfold profile
  by_cases ha : i ∈ a.left
  · simp only [ite_eq_left (hl ha),← he,Fiber.on_left k a v _ i ha,Fiber.on_right k a v hv _ i ha]
    cases s i <;> cases t i <;> rfl
  by_cases hi' : i ∈ p.right
  · simp [hi',Finset.disjoint_right.mp p.sep hi']
  have hn : i ∉ a.right := fun h ↦ hi' (hr h)
  simp only [exterior k a v _ i ha hn]
  by_cases hx : i ∈ p.left
  · have hy : p.next i ∉ a.left := fun h ↦
      Finset.disjoint_right.mp p.sep ((p.link _).mpr hx) (hl h)
    have hz : p.next i ∉ a.right := by rw [← he,a.link]; exact ha
    simp only [exterior k a v _ _ hy hz]
  simp [hx]

end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
