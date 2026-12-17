import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitThin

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

variable (K : AddSubgroup (Edge k → ZMod (radixSize k)))
variable (f : ShortRows k (carryMod k) × ShortRows k (radixSize k) → Bool)

noncomputable def cover (X : Tr) := decide (∃ a : K, f (upperTranslate k X a.val) = true)

def Stable := ∀ X : Tr, ∀ a ∈ K, f (upperTranslate k X a) = f X

theorem twice (X : Tr) (x y : Offset) :
    upperTranslate k (upperTranslate k X x) y = upperTranslate k X (x+y) := by
  simp [upperTranslate,add_assoc]

theorem stable_cover : Stable k K (cover k K f) := by
  intro X a ha
  unfold cover
  simp only [twice]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨⟨_,K.add_mem ha b.property⟩,hb⟩
  rintro ⟨b,hb⟩
  exact ⟨⟨_,K.sub_mem b.property ha⟩,by change f (upperTranslate k X (a+(b.val-a))) = true; rwa [add_sub_cancel]⟩

theorem accept_cover (X : Tr) (hx : f X = true) : cover k K f X = true := by
  apply decide_eq_true
  refine ⟨0,?_⟩
  simpa [upperTranslate] using hx

def permute (a : Offset) : Equiv.Perm (Tr) where
  toFun X := upperTranslate k X a
  invFun X := upperTranslate k X (-a)
  left_inv X := by dsimp only; rw [twice,add_neg_cancel]; simp [upperTranslate]
  right_inv X := by dsimp only; rw [twice,neg_add_cancel]; simp [upperTranslate]

theorem enumeration {m : ℕ} (hm : Fintype.card K ≤ m) :
    ∃ a : Fin m → K, Function.Surjective a := by
  let E := Fintype.equivFin K
  let a := fun i : Fin m ↦ if h : i.val < Fintype.card K then E.symm ⟨i.val,h⟩ else 0
  refine ⟨a,fun x ↦ ⟨⟨(E x).val,lt_of_lt_of_le (E x).isLt hm⟩,?_⟩⟩
  simp [a,(E x).isLt]

private theorem surj_decide {α β : Type} (a : α → β) (ha : Function.Surjective a)
    (g : β → Bool) [Decidable (∃ b, g b = true)] [Decidable (∃ i, g (a i) = true)] :
    decide (∃ b, g b = true) = decide (∃ i, g (a i) = true) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨i,rfl⟩ := ha b
    exact ⟨i,hb⟩
  rintro ⟨i,hi'⟩
  exact ⟨a i,hi'⟩

theorem cover_eq (a : Fin m → K) (ha : Function.Surjective a) :
    cover k K f = anyAlert k (fun i X ↦ f (upperTranslate k X (a i).val)) := by
  funext X
  unfold cover anyAlert
  exact @surj_decide _ _ a ha (fun b ↦ f (upperTranslate k X b.val)) _ _

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
