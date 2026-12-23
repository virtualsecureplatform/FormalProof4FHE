import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointScalar

/-! # Binary directions with one parity guess per coefficient -/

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

def parity (d : ℕ) : Pattern k (Fin d → Bool) (Fin d → Z) where
  coeff i :=
    { toFun := fun a ↦ dotProduct (binaryEmbed i) a
      map_zero' := by simp
      map_add' := fun _ _ ↦ dotProduct_add _ _ _ }
  step := 1
  separate := by
    intro i j h
    obtain ⟨x,hx⟩ := Function.ne_iff.mp h
    refine ⟨Pi.single x (if i x then 1 else -1),?_⟩
    change dotProduct (binaryEmbed i) _ = (1:Z) + dotProduct (binaryEmbed j) _
    cases hi' : i x <;> cases hj : j x <;>
      simp_all [binaryEmbed,dotProduct_single]

def parityMenu (d : ℕ) (g : Fin d → Bool) (a : Fin d → Z) : Z := dotProduct (binaryEmbed g) a

theorem parity_covers (d : ℕ) :
    Covers k (parity k d) 2 (parityMenu k d) := by
  intro w s
  let t := fun j ↦ ∑ i, (binaryEmbed s i : Z) * binaryEmbed (w i) j
  let g := fun j ↦ decide ((t j).val % 2 = 1)
  have ht (j : Fin d) : (binaryEmbed g j : Z) = t j + 2 * (-↑((t j).val / 2) : Z) := by
    have he := congrArg (Nat.cast : ℕ → Z) (Nat.mod_add_div (t j).val 2)
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_zmod_val] at he
    rw [mul_neg,← sub_eq_add_neg,← eq_sub_iff_add_eq.mpr he]
    have h : (t j).val % 2 = 0 ∨ (t j).val % 2 = 1 := by omega
    rcases h with h|h <;> simp [binaryEmbed,g,h]
  refine ⟨g,fun a ↦ ⟨∑ j, (-↑((t j).val / 2) : Z) * a j,?_⟩⟩
  have he : projection k (parity k d) w s a = ∑ j, t j * a j := by
    change (∑ i, (binaryEmbed s i : Z) * dotProduct (binaryEmbed (w i)) a) = _
    simp only [dotProduct,Finset.mul_sum,t,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
  rw [he,Finset.mul_sum,← Finset.sum_add_distrib]
  unfold parityMenu dotProduct
  apply Finset.sum_congr rfl
  intro j _
  rw [ht]
  ring

end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
