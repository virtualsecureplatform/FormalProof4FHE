import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSliceScoreBound

/-! # A constant-error threshold criterion without a tail assumption -/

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


private theorem error_bound {x y a b z w e : ℝ} (hx : 0 ≤ x)
    (ha : 49/64 ≤ a + b + (15/8)*x) (hz : z ≤ 1024*y + w) (he : a ≤ z + e)
    (hs : 128 * e < 1) (hb : w + b ≤ 3/4) :
    1 ≤ 131072 * (x+y) := by linarith

theorem circular_of_slice_threshold (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∃ K : Polynomial ℕ, ∀ᶠ i in atTop,
      ∀ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        ∃ g, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (K.eval i) ∧
          falseAlarm i f g + missed i f g (coarseUnit i) (rootRadius i) ≤ 3/4) :
    Circular := by
  apply circular_of_weak_density hl
  intro J
  obtain ⟨K,hK⟩ := h J
  obtain ⟨ε,hε,hs⟩ := affine_pseudorandom hl 0 K
  refine ⟨131072,?_⟩
  filter_upwards [hK,hs,eventually_small (scaled 128 hε)] with i hi hi' he
  intro f hf
  obtain ⟨g,hg,hg'⟩ := hi f hf
  have hp := hi' (fun _ ↦ 0) g (by
    rw [Polynomial.eval_zero]
    exact flat_plan i _ _ _) hg
  simp only [Polynomial.eval_ofNat,Nat.cast_ofNat] at he ⊢
  refine error_bound ?_ (base_missed i f g _ _) (uniform_alarm i f g)
    (sub_le_iff_le_add'.mp (abs_le.mp hp).2) he hg'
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
