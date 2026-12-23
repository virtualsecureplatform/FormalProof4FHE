import FormalProof4FHE.LWE.GSWOneCircularTensorLeading
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingNativeShift

/-! # Normal form for independent secrets and correlated errors over a power of two -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

local notation "r₀" => publicSamples k
local notation "vec" => Recycle.Vec (modulus k) N
local notation "src" => Recycle.Table vec r₀
variable {m : ℕ}

open Disclosure.Selective.Counts (radixSize upWord up_product upMask reducedSignal up_norm
  radix_factor downWord down_up_low digitWeight digit_small up_gates)
open TFHE.NoiseBounds
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "B" => GSWOneCircular.weight k
local notation "w" => (width k - cutoff k)
local notation "lo" => Fin (GSWOneCircular.weight k)
local notation "low" => Fin (publicSamples k) → Fin (dimension k) → Fin (GSWOneCircular.weight k)
local notation "hi" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "auxB" => BatchTranscript Z N M


local notation "T" => ZMod (radixSize k * radixSize k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "coef" => digitWeight k ∘ GSWMixedStoredView.weight (native k) N r₀
local notation "kind" => shape (native k) N r₀

local notation "Square" => Matrix (Fin N) (Fin N) T
local notation "VectorT" => Fin N → T
local notation "NoiseT" => Edge k → T

def shiftedError (s : Secret k) (e : NoiseT) : NoiseT :=
  fun j ↦ embedDigit k (productBit k s j) + e j

def errorPermutation : Equiv.Perm (Secret k × (NoiseT)) where
  toFun x := (x.1,shiftedError k x.1 x.2)
  invFun y := (y.1,fun j ↦ y.2 j - embedDigit k (productBit k y.1 j))
  left_inv x := by simp [shiftedError]
  right_inv y := by
    refine Prod.ext rfl ?_
    funext j
    exact add_sub_cancel _ _

def firstBody (U : Square) (x : VectorT) (s : Secret k) : VectorT :=
  U *ᵥ x + binaryEmbed s

def restBody (C : Coefficients k) (x : VectorT) (s : Secret k) (e : NoiseT) : NoiseT :=
  fun j ↦ dotProduct (C j) x + shiftedError k s e j

noncomputable def normalMasks (U : Square) (C : Coefficients k) : Coefficients k :=
  fun j ↦ -(C j ᵥ* U⁻¹)

noncomputable def normalize (U : Square) (C : Coefficients k)
    (y : VectorT) (z : NoiseT) : System k :=
  fun j ↦ (normalMasks k U C j, z j + dotProduct (normalMasks k U C j) y)

noncomputable def solveJoint (g : System k → Secret k) (U : Square) (C : Coefficients k)
    (y : VectorT) (z : NoiseT) : VectorT :=
  U⁻¹ *ᵥ (y - binaryEmbed (g (normalize k U C y z)))

theorem normalized (U : Square) (hu : IsUnit U) (C : Coefficients k) (x : VectorT)
    (s : Secret k) (e : NoiseT) :
    normalize k U C (firstBody k U x s) (restBody k C x s e) =
      equations k (normalMasks k U C) s e := by
  funext j
  refine Prod.ext rfl ?_
  simp only [normalize,firstBody,restBody,shiftedError,equations,dotProduct_add]
  rw [dotProduct_comm (binaryEmbed s),normalMasks,neg_dotProduct,
    ← dotProduct_mulVec,mulVec_mulVec,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
    one_mulVec]
  abel

theorem joint_correct (g : System k → Secret k) (U : Square) (hu : IsUnit U)
    (C : Coefficients k) (b : ℕ) (hg : decodes k g b (normalMasks k U C))
    (x : VectorT) (s : Secret k) (e : NoiseT) (he : ∀ j, (mag (e j)).natAbs ≤ b) :
    solveJoint k g U C (firstBody k U x s) (restBody k C x s e) = x := by
  rw [solveJoint,normalized k U hu,hg s e he,firstBody,add_sub_cancel_right,
    mulVec_mulVec,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),one_mulVec]

noncomputable def normalEquiv (U : Square) (hu : IsUnit U) : Equiv.Perm (Coefficients k) where
  toFun := normalMasks k U
  invFun C j := -(C j ᵥ* U)
  left_inv C := by
    funext j
    simp only [normalMasks,neg_vecMul,neg_neg,vecMul_vecMul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),vecMul_one]
  right_inv C := by
    funext j
    simp only [normalMasks,neg_vecMul,neg_neg,vecMul_vecMul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),vecMul_one]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
