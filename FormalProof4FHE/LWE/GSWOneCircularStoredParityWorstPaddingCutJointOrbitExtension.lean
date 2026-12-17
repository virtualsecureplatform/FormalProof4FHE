import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointFixedReader

open Filter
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

namespace Joint

namespace Orbit

variable {α : Type} [AddCommGroup α] (H : AddSubgroup α) (v : α)

def extend (hd : v+v ∈ H) : AddSubgroup α where
  carrier := {x | x ∈ H ∨ x-v ∈ H}
  zero_mem' := Or.inl H.zero_mem
  add_mem' := by
    rintro x y (hx|hx) (hy|hy)
    · exact Or.inl (H.add_mem hx hy)
    · right
      rw [add_sub_assoc]
      exact H.add_mem hx hy
    · right
      rw [add_comm,add_sub_assoc]
      exact H.add_mem hy hx
    left
    rw [show x+y = (x-v)+(y-v)+(v+v) by abel]
    exact H.add_mem (H.add_mem hx hy) hd
  neg_mem' := by
    rintro x (hx|hx)
    · exact Or.inl (H.neg_mem hx)
    right
    rw [show -x-v = -((x-v)+(v+v)) by abel]
    exact H.neg_mem (H.add_mem hx hd)

def pairMap (hd : v+v ∈ H) (p : Bool × H) : extend H v hd :=
  ⟨if p.1 then p.2.val + v else p.2.val, by
    split
    · right
      rw [add_sub_cancel_right]
      exact p.2.property
    exact Or.inl p.2.property⟩

noncomputable def paired (hd : v+v ∈ H) (hn : v ∉ H) : Bool × H ≃ extend H v hd :=
  Equiv.ofBijective (pairMap H v hd) (by
    constructor
    · rintro ⟨a,x⟩ ⟨b,y⟩ h
      have he := congrArg Subtype.val h
      cases a <;> cases b <;> simp [pairMap] at he ⊢
      · exact he
      · exact hn (by simpa using H.sub_mem (he ▸ x.property : y.val+v ∈ H) y.property)
      · exact hn (by simpa using H.sub_mem (he.symm ▸ y.property : x.val+v ∈ H) x.property)
      exact he
    rintro ⟨x,hx|hx⟩
    · exact ⟨(false,⟨x,hx⟩),rfl⟩
    exact ⟨(true,⟨x-v,hx⟩),Subtype.ext (sub_add_cancel x v)⟩)

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
