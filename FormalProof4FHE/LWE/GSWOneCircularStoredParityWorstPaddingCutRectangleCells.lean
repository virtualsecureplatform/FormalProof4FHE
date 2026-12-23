import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRectangleBalance

/-! # Restricting a packing to selected pairs -/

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

def retain (S : Cells) (x : MatrixZ) : MatrixZ := fun j ↦ if j ∈ S then x j else 0

variable (p : Pairing k) (B : Finset (Fin (dimension k))) (h : B ⊆ p.left)

def sub (h : B ⊆ p.left) : Pairing k :=
  ⟨B,B.image p.next,p.sep.mono h (by
    intro i hi'
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi'
    exact (p.link j).mpr (h hj)),p.next,fun _ ↦ by simp⟩

theorem sub_right (i : Fin N) : i ∈ (sub k p B h).right ↔ p.next.symm i ∈ B := by
  simpa only [sub,Equiv.apply_symm_apply] using (sub k p B h).link (p.next.symm i)

theorem base_mem (i : Fin N) : base k p i ∈ B ↔ i ∈ zone k (sub k p B h) := by
  rw [zone,Finset.mem_union,sub_right]
  change _ ↔ i ∈ B ∨ p.next.symm i ∈ B
  by_cases hr : i ∈ p.right
  · have hn : i ∉ B := fun hi' ↦ Finset.disjoint_right.mp p.sep hr (h hi')
    simp [base,hr,hn]
  have hn : p.next.symm i ∉ B := fun hi' ↦ hr (by simpa using (p.link _).mpr (h hi'))
  simp [base,hr,hn]

theorem sub_eq (i : Fin N) (hi' : base k p i ∈ B) :
    base k (sub k p B h) i = base k p i ∧ sign k (sub k p B h) i = sign k p i := by
  by_cases hr : i ∈ p.right
  · have he := (sub_right k p B h i).mpr (by simpa [base,hr] using hi')
    simp only [base,sign,ite_eq_left he,ite_eq_left hr]
    exact ⟨rfl,trivial⟩
  have hn : i ∉ (sub k p B h).right := fun hx ↦
    hr (by simpa using (p.link _).mpr (h ((sub_right k p B h i).mp hx)))
  have hh : i ∈ B := by simpa [base,hr] using hi'
  have ha : i ∈ (sub k p B h).left := hh
  simp [base,sign,hr,hn,ha,h hh]

end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
