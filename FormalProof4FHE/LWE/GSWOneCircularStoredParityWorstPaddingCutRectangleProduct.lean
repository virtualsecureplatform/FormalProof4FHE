import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRectangleCorners

/-! # Representing each noisy product by an affine form -/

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

def lift (t : (Index) → Z) (i j : Fin N) : Z :=
  let x := base k p i
  let y := base k p j
  if x = y then 0 else sign k p i * sign k p j * t (min x y,max x y)

def shift (t : (Index) → Z) : Offset :=
  fun l ↦ lift k p t l.val.1 l.val.2

def draw (r : Tape) : (Index) → Z := fun j ↦ offset k (r j)

theorem lift_draw (r : Tape) (i j : Fin N) :
    lift k p (draw k r) i j =
      sign k p i * sign k p j * scalar k r (base k p i) (base k p j) := by
  by_cases h : base k p i = base k p j <;> simp [lift,scalar,h,draw]

private theorem rewrite_product (a b u v x y r c d e : Z)
    (h : x*y + r = c + x*d + y*e) :
    (a+u*x)*(b+v*y) + u*v*r =
      (a*b+u*v*c) - (x * (-(u*b+u*v*d)) + y * (-(v*a+u*v*e))) := by
  rw [show r = c + x*d + y*e - x*y by rw [← h]; abel]
  ring

theorem represented (hl : a.left ⊆ p.left) (he : a.next = p.next)
    (v : Secret k) (hv : Fiber.mixed k a v) (r : Tape) (l : Edge k) :
    ∃ Y : (Mask) × Z, ∀ s,
      let t := Fiber.orient k a v s
      productBit k t l + shift k p (draw k (rotateTape k t r)) l =
        Y.2 - dotProduct (binaryEmbed t) Y.1 := by
  obtain ⟨a₁,h₁⟩ := signed k p a hl he v hv l.val.1
  obtain ⟨a₂,h₂⟩ := signed k p a hl he v hv l.val.2
  let i := base k p l.val.1
  let j := base k p l.val.2
  let u' := sign k p l.val.1
  let v' := sign k p l.val.2
  obtain ⟨c,d,e,h⟩ := plane k r i j
  refine ⟨(Pi.single i (-(u'*a₂+u'*v'*d)) + Pi.single j (-(v'*a₁+u'*v'*e)),
    a₁*a₂+u'*v'*c),?_⟩
  intro s
  let t := Fiber.orient k a v s
  change bit k t l.val.1 * bit k t l.val.2 + lift k p _ _ _ = _ - dotProduct _ _
  rw [h₁ s,h₂ s,lift_draw,dotProduct_add,dotProduct_single,dotProduct_single]
  exact rewrite_product k a₁ a₂ u' v' _ _ _ c d e (h t)

end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
