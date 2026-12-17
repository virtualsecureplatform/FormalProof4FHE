import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutStrideScore

/-! # Squared parity correlation ignores every multiple of the stride -/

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


omit [NeZero u] in
theorem stride_translate (j : Edge k) (w : Fin N → ℕ) (f : (PairRows) → Bool)
    (a z y : Z) (X : PairRows) :
    unitDifference k j (strideTest k j w f a z) (moveOne k j X y) =
      unitDifference k j (strideTest k j w f a (z+y)) X := by
  have he (W : PairRows) : changeUpper k (fun _ ↦ strideTable k j w a z) (moveOne k j W y) =
      changeUpper k (fun _ ↦ strideTable k j w a (z+y)) W := by
    apply Prod.ext
    · rfl
    funext i
    by_cases hi : i = j
    · subst i
      simp [changeUpper,moveOne,upperTranslate,strideTable,add_assoc,add_comm]
    simp [changeUpper,moveOne,upperTranslate,strideTable,hi]
  have hm : slide k (Pi.single j 1) (moveOne k j X y) =
      moveOne k j (slide k (Pi.single j 1) X) y := by
    simp [moveOne,slide,upperTranslate,changeUpper,add_assoc,add_comm,add_left_comm]
  simp only [unitDifference,strideTest,Function.comp_apply,hm,he]

omit [NeZero u] in
theorem stride_coeff_move (j : Edge k) (f : (PairRows) → Bool)
    (a y : Z) (X : PairRows) (s : Secret k) :
    strideCoeff k j f a X s =
      (if y.val % 2 = 0 then (1:ℝ) else -1) *
        strideCoeff k j f a (moveOne k j X (a*y)) s := by
  simp only [strideCoeff,strideScore,stride_translate,Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro v _
  rw [mul_left_comm (if y.val % 2 = 0 then (1:ℝ) else -1)]
  apply congrArg (fun x : ℝ ↦ weightSign k (bitWeights k v) s * x)
  simpa only [ZMod.natCast_zmod_val] using stride_character k a
    (fun z ↦ unitDifference k j (strideTest k j (bitWeights k v) f a z) X) y.val

omit [NeZero u] in
theorem stride_sq_move (j : Edge k) (f : (PairRows) → Bool)
    (a y : Z) (X : PairRows) (s : Secret k) :
    strideCoeff k j f a (moveOne k j X (a*y)) s ^ 2 = strideCoeff k j f a X s ^ 2 := by
  conv_rhs => rw [stride_coeff_move k j f a y]
  split <;> simp

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
