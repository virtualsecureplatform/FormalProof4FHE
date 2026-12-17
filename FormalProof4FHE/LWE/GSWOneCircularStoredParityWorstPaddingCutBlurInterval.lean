import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurPhase

/-! # Domination by a mixture of fixed affine plans -/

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


noncomputable def noise (m r : ℕ) : ProbComp (Fin m → Z) :=
  ProbComp.sampleIID m (UniformInterval.draw D r)

theorem half_share (m r : ℕ) (hr : 2*m ≤ r) :
    1 ≤ 2 * Disclosure.Selective.Counts.share m r 1 := by
  have hs := share_lower m r 1
  have ht : 2 * (m:ℝ) * (((1:ℕ):ℝ) / (2*r+1)) ≤ 1/2 := by
    rw [← mul_div_assoc]
    have hh : 2*(m:ℝ) ≤ r := by exact_mod_cast hr
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    push_cast
    linarith
  linarith

theorem smear_bound (a : Layout k m) (s : Secret k) (r : ℕ) (hr : 2*m ≤ r)
    (F : (Vec) → ℝ) (hf : ∀ z, 0 ≤ F z) :
    expectation (noise k m r) F ≤
      2 * expectation (noise k m (r+1)) (fun z ↦ F (secretOffset k a s + z)) := by
  have h := ticket_embed r 1 (secretOffset k a s) (offset_bound k a s) F hf
  have hn : 0 ≤ expectation (noise k m r) F := by
    unfold expectation
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left hn (half_share m r hr)

theorem single_bound (a : Layout k m) (s : Secret k) (r : ℕ) (hr : 2*m ≤ r)
    (d : ℕ) (e : Edge k → ℤ) (F : (PairRows) → Bool) :
    expectation (noise k m r) (fun z ↦
      𝔼 A : PairMasks, flag (F (move k a z (coarseView k d A s e)) = true)) ≤
    2 * expectation (noise k m (r+1)) (fun z ↦
      𝔼 A : PairMasks, flag (F (respond k (fun _ ↦ table k a z (maskOff k a.U s)) s
        (deletePair k s (coarseView k d A s e))) = true)) := by
  refine (smear_bound k a s r hr _ ?_).trans ?_
  · intro z
    apply Finset.expect_nonneg
    intro A _
    unfold flag
    split <;> norm_num
  · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    apply Span.mono_E
    intro z
    exact (actual_mean k a s z d e (fun X ↦ flag (F X = true))).le

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
