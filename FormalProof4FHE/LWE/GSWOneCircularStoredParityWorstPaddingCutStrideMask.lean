import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutStrideComponent

/-! # Shifting one mask to implement any requested parity -/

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


def strideTable (j : Edge k) (w : Fin N → ℕ) (a z : Z) : ShortRows k D :=
  fun i ↦ if i = j then (fun t ↦ -(a*(w t : Z)),z) else (0,0)

theorem stride_dot (w : Fin N → ℕ) (s : Secret k) (a : Z) :
    dotProduct (binaryEmbed s) (fun t ↦ -(a*(w t : Z))) = -(a*(strideSum k w s : Z)) := by
  simp only [dotProduct,strideSum,Nat.cast_sum,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro t _
  cases ht : s t <;> simp [binaryEmbed,ht]

omit [NeZero u] in
theorem stride_response (j : Edge k) (w : Fin N → ℕ) (s : Secret k)
    (a z : Z) (X : PairRows) :
    respond k (fun _ ↦ strideTable k j w a z) s X =
      moveOne k j X (z + a*(strideSum k w s : Z)) := by
  apply Prod.ext
  · rfl
  funext i
  by_cases hi : i = j
  · subst i
    simp [respond,planValue,moveOne,upperTranslate,strideTable,stride_dot]
  simp [respond,planValue,moveOne,upperTranslate,strideTable,hi]

noncomputable def strideRead (j : Edge k) (w : Fin N → ℕ) (f : (PairRows) → Bool)
    (s : Secret k) (X : PairRows) (a z : Z) :=
  weightSign k w s * unitDifference k j f
    (respond k (fun _ ↦ strideTable k j w a z) s X)

omit [NeZero u] in
theorem stride_point (j : Edge k) (w : Fin N → ℕ) (f : (PairRows) → Bool)
    (s : Secret k) (X : PairRows) (a : Z) :
    strideBand k a (stepCurve k j f X) =
      𝔼 t : Z, (strideRead k j w f s X a (2*a*t) -
        strideRead k j w f s X a (2*a*t+a)) := by
  rw [stride_character k a _ (strideSum k w s)]
  simp only [weightSign,strideBand,strideMean,mul_sub,Finset.mul_expect,
    strideRead,stride_response,stepCurve,Finset.expect_sub_distrib]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
