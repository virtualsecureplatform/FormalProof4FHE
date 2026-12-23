import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurLayout

/-! # Cancellation of products internal to the hidden set -/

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


local notation "High" => ShortMasks k D
local notation "Rows" => ShortRows k D
local notation "Vec" => Fin m → Z

namespace Blur


theorem phase (a : Layout k m) (s : Secret k) (z : Vec) (l : Edge k) :
    productBit k s l =
      dotProduct (binaryEmbed s) (displacement k a (secretOffset k a s + z) l) +
      entryValue k s (table k a z (maskOff k a.U s) l) := by
  by_cases h : insidePair k a.U l
  · simp only [displacement,table,dite_eq_left h,Pi.add_apply,offset_on,entryValue,dotProduct_single]
    cases h1 : s l.val.1 <;> cases h2 : s l.val.2 <;>
      simp [binaryEmbed,productBit,h1,h2]
  simp only [displacement,table,dite_eq_right h,dotProduct_zero,zero_add,entryValue]
  by_cases ha : l.val.1 ∈ a.U
  · have hb : l.val.2 ∉ a.U := fun hh ↦ h ⟨ha,hh⟩
    cases h1 : s l.val.1 <;> cases h2 : s l.val.2 <;>
      simp [graphTable,ha,hb,productBit,maskOff,dotProduct_single,binaryEmbed,h1,h2]
  cases h1 : s l.val.1 <;> cases h2 : s l.val.2 <;>
    simp [graphTable,ha,productBit,maskOff,dotProduct_single,binaryEmbed,h1,h2]

omit [NeZero u] in
theorem frame_eq (a : Layout k m) (s : Secret k) (z : Vec) (h : ShortRows k u)
    (c : Edge k → Z) (B : High) :
    move k a (secretOffset k a s + z) (frame k h s (c + productBit k s) B) =
      respond k (fun _ ↦ table k a z (maskOff k a.U s)) s
        (frame k h s c (B + displacement k a (secretOffset k a s + z))) := by
  apply Prod.ext
  · rfl
  funext l
  apply Prod.ext
  · rfl
  simp only [move,frame,respond,planValue,Pi.add_apply,dotProduct_add,phase k a s z l,entryValue]
  abel

theorem actual_mean (a : Layout k m) (s : Secret k) (z : Vec) (d : ℕ) (e : Edge k → ℤ)
    (F : (PairRows) → ℝ) :
    (𝔼 A : PairMasks, F (move k a (secretOffset k a s + z) (coarseView k d A s e))) =
      𝔼 A : PairMasks, F (respond k (fun _ ↦ table k a z (maskOff k a.U s)) s
        (deletePair k s (coarseView k d A s e))) := by
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product]
  apply Finset.expect_congr rfl
  intro A _
  apply Fintype.expect_equiv (Equiv.addRight (displacement k a (secretOffset k a s + z)))
  intro B
  simp only [delete_frame]
  simp only [coarse_frame,frame_eq]
  rfl

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
