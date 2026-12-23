import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurPairedCriterion

/-! # Prescribing the exterior and the parity of every pair -/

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




namespace Blur.Binary.Paired

local notation "ww" => ((width k - cutoff k) + (width k - cutoff k))
local notation "Row" => Fin N → T
local notation "Rows" => ShortRows k D
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

namespace Fiber

variable (p : Pairing k) (b : Secret k)

def plug (s : Secret k) : Secret k := fun i ↦ if i ∈ p.left then s i else b i

def orient (s : Secret k) := shear k p (plug k p b s)

theorem fixed (s : Secret k) :
    maskOff k p.left (plug k p b s) = maskOff k p.left b := by
  funext i
  by_cases h : i ∈ p.left <;> simp [maskOff,plug,h]

theorem exterior (s : Secret k) :
    maskOff k (zone k p) (orient k p b s) = maskOff k (zone k p) b := by
  funext i
  by_cases h : i ∈ zone k p
  · simp [maskOff,h]
  have hh := h
  simp only [zone,Finset.mem_union,not_or] at hh
  simp [orient,shear,plug,hh.1,hh.2,maskOff,h]

def replaceRows (e : Secret k) (X : System k) : System k :=
  fun j ↦ ((X j).1, (X j).2 + dotProduct
    (binaryEmbed (maskOff k p.left b) - binaryEmbed e : Row) (X j).1)

theorem bij (e : Secret k) : Function.Bijective (replaceRows k p b e) := by
  apply Finite.injective_iff_bijective.mp
  intro X Y h
  funext j
  have ha := congrArg Prod.fst (congrFun h j)
  have hb := congrArg Prod.snd (congrFun h j)
  simp only [replaceRows] at ha hb
  rw [ha] at hb
  exact Prod.ext ha (add_right_cancel hb)

theorem replace_eq (s : Secret k) (A : Coefficients k) (e : NoiseT) :
    replaceRows k p b (maskOff k p.left s) (basicRows k A s e) =
      basicRows k A (plug k p b s) e := by
  have hv : (binaryEmbed (plug k p b s) : Row) = binaryEmbed s +
      (binaryEmbed (maskOff k p.left b) - binaryEmbed (maskOff k p.left s) : Row) := by
    funext i
    by_cases h : i ∈ p.left <;> simp [binaryEmbed,maskOff,plug,h]
  funext j
  simp only [replaceRows,basicRows,hv,add_dotProduct,add_right_comm]

end Fiber
end Blur.Binary.Paired

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
