import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSliceScoreConditional

/-! # Uniform control over all choices of the hidden coordinates -/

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


noncomputable def adviceGap (U : Finset (Fin N)) (f : (Tr) → Bool)
    (g : Secret k → (Tr) → Bool) :=
  1 - (uniformError k U f g + adviceError k U f g (coarseUnit k) (rootRadius k))

private theorem short_arithmetic {a b c x y t u e r : ℝ} (hx : 0 ≤ x)
    (ha : a ≤ t + 4*y) (hb : 1 ≤ b + u + 4*c) (hc : c ≤ x+4*(y+e))
    (hd : b ≤ a+r) : 1 - (t+u) ≤ 20*(x+y) + (16*e+r) := by
  linarith

theorem advice_bound (hl : Hard dimension) (J K : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i)))
        (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool)
        (g : Secret i → ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.card = hiddenSize i →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        (∀ e, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g e} (K.eval i)) →
        adviceGap i U f g ≤ 20*densityLoss i f + ε i := by
  obtain ⟨ε,hε,hs⟩ := affine_pseudorandom hl 0 J
  obtain ⟨η,hη,ht⟩ := outer_coarse_upper_of_bound (sub_outer hl) 0 K
  have he : negligible (fun i ↦ ENNReal.ofReal (16*ε i)) := by
    simpa only [Polynomial.eval_ofNat,Nat.cast_ofNat] using scaled 16 hε
  refine ⟨_,negligible_ofReal_add he hη,?_⟩
  filter_upwards [hs,ht] with i hi hi'
  intro U f g hu hf hg
  have hp := hi' U (fun _ _ ↦ 0) g hu (by
    rw [Polynomial.eval_zero]
    exact fun _ ↦ flat_plan i _ _ _) hg
  refine short_arithmetic ?_ (advice_uniform i U f g) (advice_base i U f g _ _)
    ((advice_residual i U f _ _).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 4)))) hp
  · unfold genuineReject
    apply Finset.expect_nonneg
    intro A _
    apply Finset.expect_nonneg
    intro s _
    apply Finset.expect_nonneg
    intro x _
    unfold flag
    split <;> norm_num
  · apply Finset.expect_le Finset.univ_nonempty
    intro w _
    have hw := hi (constantPlan i w) f (by
      rw [Polynomial.eval_zero]
      exact flat_plan i _ _ (fun r ↦ (0,w r))) hf
    exact sub_le_iff_le_add'.mp (abs_le.mp hw).2

end SliceScore

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
