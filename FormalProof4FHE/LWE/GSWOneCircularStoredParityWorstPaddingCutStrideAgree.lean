import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutStrideTrial

/-! # Predicting agreement of two independent subset parities -/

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


def trialEven (s v : Secret k) : Bool := decide (strideSum k (bitWeights k v) s % 2 = 0)

private theorem agree_flag (s v w : Secret k) (x y : Bool) :
    flag ((x = y) ↔ (trialEven k s v = trialEven k s w)) =
      1/2 + (trialSign (trialCorrect k s v x) * trialSign (trialCorrect k s w y)) / 2 := by
  unfold trialCorrect trialEven
  generalize decide (strideSum k (bitWeights k v) s % 2 = 0) = b
  generalize decide (strideSum k (bitWeights k w) s % 2 = 0) = c
  cases b <;> cases c <;> cases x <;> cases y <;> norm_num [flag,trialSign]

noncomputable def agreeHit (j : Edge k) (f : (PairRows) → Bool) (a : Z)
    (X : PairRows) (s : Secret k) :=
  𝔼 v, 𝔼 t, 𝔼 c, 𝔼 h, 𝔼 w, 𝔼 z, 𝔼 l, 𝔼 p,
    flag ((strideTrial k j f a X v t c h = strideTrial k j f a X w z l p) ↔
      (trialEven k s v = trialEven k s w))

private theorem agree_mean {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (F : α → β → Bool → Bool → ℝ) :
    (𝔼 v, 𝔼 t, 𝔼 c, 𝔼 h, 𝔼 w, 𝔼 z, 𝔼 l, 𝔼 p, (1/2 + F v t c h * F w z l p / 2)) =
      1/2 + (𝔼 v, 𝔼 t, 𝔼 c, 𝔼 h, F v t c h)^2 / 2 := by
  simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
    ← Finset.expect_div,← Finset.mul_expect,← Finset.expect_mul,sq]

omit [NeZero u] in
theorem agree_hit_eq (j : Edge k) (f : (PairRows) → Bool) (a : Z)
    (X : PairRows) (s : Secret k) :
    agreeHit k j f a X s = 1/2 + strideCoeff k j f a X s ^ 2 / 8 := by
  simp only [agreeHit,agree_flag]
  rw [agree_mean (fun v t c h ↦ trialSign (trialCorrect k s v (strideTrial k j f a X v t c h))),
    stride_trial_bias]
  ring

noncomputable def erasedHit (j : Edge k) (f : (PairRows) → Bool) (d b r : ℕ) :=
  𝔼 V : (Fin N → Z) × Z,
    withTrim k j d b (fun X s ↦ agreeHit k j f (2^r) (strideBlind k j (2^r) V X) s)

theorem erased_hit_eq (j : Edge k) (f : (PairRows) → Bool) (d b r : ℕ) :
    erasedHit k j f d b r = 1/2 + strideEnergy k j f d b r / 8 := by
  simp only [erasedHit,agree_hit_eq,strideEnergy,withTrim,
    Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,Finset.expect_div]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
