import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSliceScoreCompare

/-! # Prediction of the public threshold on a balanced mixture -/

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
local notation "Vec" => Edge k → Z

namespace SliceScore

local notation "Profile" => Secret k → (Vec) → ℝ


noncomputable def predictionGap (f g : (Tr) → Bool) :=
  1 - (lossOnUniform k f g + lossOnBase k f g (coarseUnit k) (rootRadius k))

noncomputable def densityLoss (f : (Tr) → Bool) :=
  genuineReject k f (coarseUnit k) (rootRadius k) + density f

private theorem gap_arithmetic {a b c x y t u e r : ℝ} (hx : 0 ≤ x)
    (ha : a ≤ t + 4*y) (hb : 1 ≤ b + u + 4*c) (hc : c ≤ x+(y+e))
    (hd : b ≤ a+r) : 1 - (t+u) ≤ 8*(x+y) + (4*e+r) := by
  linarith

theorem gap_bound (hl : Hard dimension) (J K : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ f g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (K.eval i) →
        predictionGap i f g ≤ 8*densityLoss i f + ε i := by
  obtain ⟨ε,hε,hs⟩ := residual_bound hl J
  obtain ⟨η,hη,ht⟩ := affine_pseudorandom hl 0 K
  have he : negligible (fun i ↦ ENNReal.ofReal (4*ε i)) := by
    simpa only [Polynomial.eval_ofNat,Nat.cast_ofNat] using scaled 4 hε
  refine ⟨_,negligible_ofReal_add he hη,?_⟩
  filter_upwards [hs,ht] with i hi hi'
  intro f g hf hg
  have hp := hi' (fun _ ↦ 0) g (by
    rw [Polynomial.eval_zero]
    exact flat_plan i _ _ _) hg
  refine gap_arithmetic ?_ (compare_uniform i f g) (compare_base i f g _ _)
    (hi f hf) (sub_le_iff_le_add'.mp (abs_le.mp hp).2)
  unfold genuineReject
  apply Finset.expect_nonneg
  intro A _
  apply Finset.expect_nonneg
  intro s _
  apply Finset.expect_nonneg
  intro x _
  unfold flag
  split <;> norm_num

end SliceScore

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
