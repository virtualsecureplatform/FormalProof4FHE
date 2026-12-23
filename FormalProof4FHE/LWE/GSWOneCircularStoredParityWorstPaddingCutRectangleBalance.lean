import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRectangleSecurity

/-! # Exact cancellation on each two-by-two block -/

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

theorem transpose (t : (Index) → Z) (i j : Fin N) :
    lift k p t i j = lift k p t j i := by
  unfold lift
  dsimp only
  rw [min_comm (base k p i),max_comm (base k p i),mul_comm (sign k p i)]
  by_cases h : base k p i = base k p j
  · simp [h]
  simp [h,Ne.symm h]

theorem cancel (t : (Index) → Z) (i j : Fin N) (hi' : i ∈ p.left) :
    lift k p t i j + lift k p t (p.next i) j = 0 := by
  have hr := (p.link i).mpr hi'
  have he : base k p (p.next i) = base k p i := by
    simp [base,hr,left_only k p i hi']
  simp only [lift,he,sign,ite_eq_right (left_only k p i hi'),ite_eq_left hi',ite_eq_left hr]
  split <;> ring

theorem diagonal (t : (Index) → Z) (i : Fin N) (hi' : i ∈ p.left) :
    lift k p t i (p.next i) = 0 := by
  simp [lift,base,(p.link i).mpr hi',left_only k p i hi']

theorem outside (t : (Index) → Z) (i j : Fin N) (hi' : i ∉ zone k p) :
    lift k p t i j = 0 := by
  simp only [zone,Finset.mem_union,not_or] at hi'
  simp [lift,sign,hi'.1,hi'.2]

theorem incident (t : (Index) → Z) (j : Fin N) : ∑ i, lift k p t i j = 0 := by
  rw [fold_pair k p]
  have hh : ∑ i ∈ (p.left ∪ p.right)ᶜ, lift k p t i j = 0 := by
    exact Finset.sum_eq_zero fun i h ↦ outside k p t i j (Finset.mem_compl.mp h)
  rw [hh,add_zero]
  exact Finset.sum_eq_zero fun i h ↦ cancel k p t i j h

end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
