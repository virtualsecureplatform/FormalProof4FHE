import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonVariation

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
def weight (z : Secret k) := (Finset.univ.filter fun i ↦ z i = true).card

def ball (d : ℕ) := Finset.univ.filter fun z : Secret k ↦ weight k z ≤ d

def positions (d : ℕ) (a : Fin d → Option (Fin N)) : Secret k :=
  fun i ↦ decide (∃ j, a j = some i)

theorem ball_bound (d : ℕ) : (ball k d).card ≤ (N+1)^d := by
  have hs : ball k d ⊆ Finset.univ.image (positions k d) := by
    intro z hz
    have hw : weight k z ≤ d := (Finset.mem_filter.mp hz).2
    let S := Finset.univ.filter fun i ↦ z i = true
    have hl : Fintype.card S ≤ d := by simpa only [Fintype.card_coe,S,weight] using hw
    let E := Fintype.equivFin S
    let a : Fin d → Option (Fin N) := fun j ↦
      if h : j.val < Fintype.card S then some (E.symm ⟨j.val,h⟩).val else none
    refine Finset.mem_image.mpr ⟨a,Finset.mem_univ _,?_⟩
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [positions,decide_eq_true_eq]
    constructor
    · rintro ⟨j,hj⟩
      unfold a at hj
      split at hj
      next h =>
        rw [← Option.some.inj hj]
        exact (Finset.mem_filter.mp (E.symm ⟨j.val,h⟩).property).2
      contradiction
    intro hi'
    let x : S := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi'⟩⟩
    refine ⟨⟨(E x).val,lt_of_lt_of_le (E x).isLt hl⟩,?_⟩
    simp only [a,dite_eq_left (E x).isLt,Fin.eta,Equiv.symm_apply_apply]
    rfl
  refine (Finset.card_le_card hs).trans (Finset.card_image_le.trans ?_)
  simp

def balls (d : ℕ) (S : Finset (Secret k)) :=
  S.biUnion fun z ↦ (ball k d).image (Blur.Binary.flip k z)

theorem balls_bound (d : ℕ) (S : Finset (Secret k)) :
    (balls k d S).card ≤ S.card * (N+1)^d := by
  refine Finset.card_biUnion_le.trans ?_
  simpa using Finset.sum_le_sum (s := S) (fun z _ ↦
    (Finset.card_image_le (f := Blur.Binary.flip k z) (s := ball k d)).trans (ball_bound k d))

theorem near (d : ℕ) (S : Finset (Secret k)) (w : Secret k) :
    w ∈ balls k d S ↔ ∃ z ∈ S, weight k (Blur.Binary.flip k z w) ≤ d := by
  simp only [balls,Finset.mem_biUnion,Finset.mem_image,ball,Finset.mem_filter,
    Finset.mem_univ,true_and,← Equiv.eq_symm_apply,exists_eq_right]
  rfl

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
