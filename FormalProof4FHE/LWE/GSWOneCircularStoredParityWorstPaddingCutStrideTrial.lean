import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutStrideBlind

/-! # A four-way Boolean trial for the signed difference -/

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


def strideTrial (j : Edge k) (f : (PairRows) → Bool) (a : Z)
    (X : PairRows) (v : Secret k) (t : Z) (c h : Bool) : Bool :=
  let g := strideTest k j (bitWeights k v) f a (if c then 2*a*t+a else 2*a*t)
  let y := g (if h then slide k (Pi.single j 1) X else X)
  if c = h then y else !y

noncomputable def trialSign (x : Bool) : ℝ := if x then 1 else -1

private theorem trial_mean (g : Bool → Bool → Bool) :
    (𝔼 c, 𝔼 h, trialSign (if c = h then g c h else !(g c h))) =
      ((flag (g false false = true) - flag (g false true = true)) -
        (flag (g true false = true) - flag (g true true = true))) / 2 := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,Fintype.card_bool]
  cases g false false <;> cases g false true <;> cases g true false <;> cases g true true <;>
    norm_num [trialSign,flag]

omit [NeZero u] in
theorem stride_trial_mean (j : Edge k) (f : (PairRows) → Bool) (a : Z)
    (X : PairRows) (v : Secret k) :
    (𝔼 t, 𝔼 c, 𝔼 h, trialSign (strideTrial k j f a X v t c h)) =
      strideScore k j f a X v / 2 := by
  unfold strideScore strideBand strideMean
  rw [← Finset.expect_sub_distrib,Finset.expect_div]
  apply Finset.expect_congr rfl
  intro t _
  let G := fun c h : Bool ↦ strideTest k j (bitWeights k v) f a
    (if c then 2*a*t+a else 2*a*t) (if h then slide k (Pi.single j 1) X else X)
  simpa only [G,unitDifference,Bool.false_eq_true,ite_false,ite_true,strideTrial] using!
    trial_mean G

def trialCorrect (s v : Secret k) (x : Bool) : Bool :=
  decide (x = decide (strideSum k (bitWeights k v) s % 2 = 0))

theorem trial_correct_sign (s v : Secret k) (x : Bool) :
    trialSign (trialCorrect k s v x) = weightSign k (bitWeights k v) s * trialSign x := by
  by_cases h : strideSum k (bitWeights k v) s % 2 = 0 <;> cases x <;>
    norm_num [trialCorrect,trialSign,weightSign,h]

omit [NeZero u] in
theorem stride_trial_bias (j : Edge k) (f : (PairRows) → Bool) (a : Z)
    (X : PairRows) (s : Secret k) :
    (𝔼 v, 𝔼 t, 𝔼 c, 𝔼 h,
      trialSign (trialCorrect k s v (strideTrial k j f a X v t c h))) =
      strideCoeff k j f a X s / 2 := by
  simp only [trial_correct_sign,← Finset.mul_expect,stride_trial_mean,strideCoeff,
    ← mul_div_assoc,Finset.expect_div]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
