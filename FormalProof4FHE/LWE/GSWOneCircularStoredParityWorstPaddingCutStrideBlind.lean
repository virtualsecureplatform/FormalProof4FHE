import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutStrideSquare

/-! # Randomizing the upper part of one mask and body preserves the second moment -/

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


def stridePad (j : Edge k) (a : Z) (V : (Fin N → Z) × Z) : ShortRows k D :=
  fun i ↦ if i = j then (fun t ↦ a*V.1 t,a*V.2) else (0,0)

def strideBlind (j : Edge k) (a : Z) (V : (Fin N → Z) × Z) : (PairRows) → (PairRows) :=
  changeUpper k (fun _ ↦ stridePad k j a V)

omit [NeZero u] in
theorem stride_pad_response (j : Edge k) (a : Z) (V : (Fin N → Z) × Z)
    (X : PairRows) (s : Secret k) :
    respond k (fun _ ↦ stridePad k j a V) s X =
      moveOne k j X (a*(V.2 - dotProduct (binaryEmbed s) V.1)) := by
  apply Prod.ext
  · rfl
  funext i
  by_cases hi : i = j
  · subst i
    have hd : dotProduct (binaryEmbed s) (fun t ↦ a*V.1 t) =
        a * dotProduct (binaryEmbed s) V.1 := by
      simp [dotProduct,Finset.mul_sum,mul_left_comm]
    simp [respond,planValue,moveOne,upperTranslate,stridePad,hd,mul_sub]
  simp [respond,planValue,moveOne,upperTranslate,stridePad,hi]

theorem stride_blind_sq (j : Edge k) (a : Z) (V : (Fin N → Z) × Z)
    (f : (PairRows) → Bool) (d b : ℕ) :
    withTrim k j d b (fun X s ↦ (strideCoeff k j f a (strideBlind k j a V X) s)^2) =
      withTrim k j d b (fun X s ↦ (strideCoeff k j f a X s)^2) := by
  unfold withTrim
  conv_lhs => rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro s _
  conv_lhs => rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro x _
  apply Fintype.expect_equiv (planShift k (fun _ ↦ stridePad k j a V) s (integerBox k b x))
  intro A
  simp only [strideBlind,← trim_sim,stride_pad_response,stride_sq_move]

noncomputable def strideEnergy (j : Edge k) (f : (PairRows) → Bool) (d b r : ℕ) :=
  𝔼 V : (Fin N → Z) × Z,
    withTrim k j d b (fun X s ↦ (strideCoeff k j f (2^r) (strideBlind k j (2^r) V X) s)^2)

theorem stride_energy_eq (j : Edge k) (f : (PairRows) → Bool) (d b r : ℕ) :
    strideEnergy k j f d b r =
      withTrim k j d b (fun X s ↦ (strideCoeff k j f (2^r) X s)^2) := by
  simp only [strideEnergy,stride_blind_sq,Finset.expect_const Finset.univ_nonempty]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
