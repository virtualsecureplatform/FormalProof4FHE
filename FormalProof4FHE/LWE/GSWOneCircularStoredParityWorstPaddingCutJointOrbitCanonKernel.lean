import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonDigit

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

namespace Canon

variable (K : AddSubgroup (Edge k → ZMod (radixSize k)))

variable (p : Pivot k K)

def read (X : Tr) := digit k p.i (X.2 p.j).2

def deltaOf (X : Tr) : Offset := if read k K p X then p.v else 0

def step (X : Tr) := upperTranslate k X (deltaOf k K p X)

theorem step_mem (X : Tr) : deltaOf k K p X ∈ K := by
  unfold deltaOf
  split
  · exact p.mem
  exact K.zero_mem

theorem response (hk : 1 ≤ k) (X : Tr) (a : Offset) (ha : a ∈ K) :
    read k K p (upperTranslate k X a) = (digit k p.i (a p.j) ^^ read k K p X) :=
  digit_add k hk p.i p.lt _ _ (p.low a ha)

theorem clear (hk : 1 ≤ k) (X : Tr) : read k K p (step k K p X) = false := by
  rw [step,response k K p hk _ _ (step_mem k K p X)]
  unfold deltaOf
  cases read k K p X
  · simp [digit]
  simp [p.one]

def kernel (hk : 1 ≤ k) : AddSubgroup (Offset) where
  carrier := {a | a ∈ K ∧ digit k p.i (a p.j) = false}
  zero_mem' := ⟨K.zero_mem,by simp [digit]⟩
  add_mem' := by
    rintro a b ⟨ha,hx⟩ ⟨hb,hy⟩
    exact ⟨K.add_mem ha hb,by rw [Pi.add_apply,digit_add k hk _ p.lt _ _ (p.low b hb),hy,hx]; rfl⟩
  neg_mem' := by
    rintro a ⟨ha,hx⟩
    have he := digit_add k hk _ p.lt (-a p.j) _ (p.low a ha)
    rw [hx,neg_add_cancel,Bool.false_xor] at he
    exact ⟨K.neg_mem ha,he.symm.trans (by simp [digit])⟩

theorem halves (hk : 1 ≤ k) :
    2 * Fintype.card (kernel k K p hk) ≤ Fintype.card K := by
  let U := kernel k K p hk
  have hd : p.v + p.v ∈ U := by
    refine ⟨K.add_mem p.mem p.mem,?_⟩
    rw [Pi.add_apply,digit_add k hk _ p.lt _ _ (p.low _ p.mem),p.one]
    rfl
  have hn : p.v ∉ U := fun h ↦ (by decide : true ≠ false) (p.one.symm.trans h.2)
  rw [← (double U (fun _ ↦ 0) p.v hd hn).1]
  have hs : extend U p.v hd ≤ K := by
    rintro a (h|h)
    · exact h.1
    simpa using K.add_mem h.1 p.mem
  exact Fintype.card_le_of_injective (fun a : extend U p.v hd ↦ (⟨_,hs a.property⟩ : K))
    (by intro x y h; exact Subtype.ext (congrArg (fun b : K ↦ b.val) h))

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
