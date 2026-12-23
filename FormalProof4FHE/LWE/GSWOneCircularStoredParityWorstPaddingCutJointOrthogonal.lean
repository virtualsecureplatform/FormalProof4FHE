import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRectangleBlock

/-! # Projection onto a finite family of translation symmetries -/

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

namespace Joint

variable {α β ι : Type} [AddCommGroup α] [Fintype α] [AddCommGroup β] [Fintype β]

noncomputable def line (L : β →+ α) (f : α → ℝ) (x : α) := 𝔼 a, f (x + L a)

omit [Fintype α] in
theorem period (L : β →+ α) (f : α → ℝ) (x : α) (a : β) :
    line L f (x + L a) = line L f x := by
  apply Fintype.expect_equiv (Equiv.addLeft a)
  intro b
  change _ = f (x + L (a+b))
  rw [map_add,add_assoc]

theorem project (L : β →+ α) (f : α → ℝ) :
    (𝔼 x, f x * line L f x) = 𝔼 x, (line L f x)^2 := by
  have he (a : β) : (𝔼 x, f (x + L a) * line L f x) = 𝔼 x, f x * line L f x := by
    apply Fintype.expect_equiv (Equiv.addRight (L a))
    intro x
    simp only [Equiv.coe_addRight,period]
  have hh (x : α) : (line L f x)^2 = 𝔼 a, f (x + L a) * line L f x := by
    rw [← Finset.expect_mul,sq]
    rfl
  simp only [hh]
  rw [Finset.expect_comm]
  symm
  exact (Finset.expect_congr rfl (fun a _ ↦ he a)).trans (Finset.expect_const Finset.univ_nonempty _)

def delta (z : α) (f : α → ℝ) (x : α) := f (x+z) - f x

omit [Fintype α] in
theorem commute (L : β →+ α) (f : α → ℝ) (z x : α) :
    line L (delta z f) x = delta z (line L f) x := by
  simp only [line,delta,add_right_comm x _ z,Finset.expect_sub_distrib]

theorem orthogonal (L : ι → β →+ α) (z : α)
    (hs : ∀ i j, i ≠ j → ∃ a, L i a = z + L j a)
    (f : α → ℝ) (i j : ι) (h : i ≠ j) :
    (𝔼 x, line (L i) (delta z f) x * line (L j) (delta z f) x) = 0 := by
  obtain ⟨a,ha⟩ := hs i j h
  conv_lhs => arg 2; ext x; rhs; rw [commute]; unfold delta
  apply move_cancel _ _ _ (L i a) (fun x ↦ period _ _ x a)
  intro x
  rw [ha,← add_assoc,period]

end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
