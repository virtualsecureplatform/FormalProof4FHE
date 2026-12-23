import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutStrideCriterion

/-! # A parity correlation depending only on the observed transcript -/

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


def bitWeights (v : Secret k) : Fin N → ℕ := fun i ↦ (v i).toNat

noncomputable def strideScore (j : Edge k) (f : (PairRows) → Bool) (a : Z)
    (X : PairRows) (v : Secret k) : ℝ :=
  strideBand k a (fun z ↦ unitDifference k j (strideTest k j (bitWeights k v) f a z) X)

noncomputable def strideCoeff (j : Edge k) (f : (PairRows) → Bool) (a : Z)
    (X : PairRows) (s : Secret k) : ℝ :=
  𝔼 v : Secret k, weightSign k (bitWeights k v) s * strideScore k j f a X v

noncomputable def withTrim (j : Edge k) (d b : ℕ) (G : (PairRows) → Secret k → ℝ) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    G (trimmed k (pairEnds k j) s (coarseView k d A s (integerBox k b x))) s

theorem stride_diff_mean (j : Edge k) (w : Fin N → ℕ) (f : (PairRows) → Bool)
    (d b : ℕ) (a z : Z) :
    strideDiff k j w f d b a z = withTrim k j d b
      (fun X s ↦ weightSign k w s * unitDifference k j (strideTest k j w f a z) X) := by
  simp only [strideDiff,strideBias,withTrim,unitDifference,Function.comp_apply,mul_sub,Finset.expect_sub_distrib]

theorem trim_average {α : Type} [Fintype α] (j : Edge k) (d b : ℕ)
    (G : α → (PairRows) → Secret k → ℝ) :
    (𝔼 t, withTrim k j d b (G t)) = withTrim k j d b (fun X s ↦ 𝔼 t, G t X s) := by
  unfold withTrim
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro A _
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro s _
  rw [Finset.expect_comm]

theorem stride_score_mean (j : Edge k) (f : (PairRows) → Bool) (d b r : ℕ)
    (v : Secret k) :
    withTrim k j d b (fun X s ↦
      weightSign k (bitWeights k v) s * strideScore k j f (2^r) X v) =
        strideComponent k j f d b r := by
  rw [stride_identity k j (bitWeights k v),Finset.expect_sub_distrib]
  simp only [stride_diff_mean,trim_average]
  simp only [strideScore,strideBand,strideMean,
    withTrim,mul_sub,Finset.mul_expect,Finset.expect_sub_distrib]

theorem stride_coeff_mean (j : Edge k) (f : (PairRows) → Bool) (d b r : ℕ) :
    withTrim k j d b (strideCoeff k j f (2^r)) = strideComponent k j f d b r := by
  have hm := Finset.expect_congr (rfl : (Finset.univ : Finset (Secret k)) = Finset.univ)
    (fun v _ ↦ stride_score_mean k j f d b r v)
  rw [trim_average,Finset.expect_const Finset.univ_nonempty] at hm
  exact hm

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
