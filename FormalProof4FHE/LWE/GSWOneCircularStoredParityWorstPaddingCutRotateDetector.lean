import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRotateTransfer

/-! # A low-density Boolean detector for large rotated scores -/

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
local notation "Scores" => (PairRows) → ℝ


theorem base_indicator (g : (PairRows) → Bool) (d b : ℕ) :
    baseMean k (fun X ↦ flag (g X = true)) d b =
      affineAccept k (fun _ ↦ 0) g d b := by
  have h (s : Secret k) (X : PairRows) : respond k (fun _ ↦ 0) s X = X := by
    simp [respond,planValue]
  simp only [baseMean,affineAccept,h]

def ScoreDetector (f g : (Tr) → Bool) (C : ℕ) :=
  density g ≤ 16 * density f ∧
    baseMean k (rotatedTest k f) (coarseUnit k) (rootRadius k) ≤
      1/2 + (C:ℝ) * baseMean k (fun X ↦ flag (g X = true)) (coarseUnit k) (rootRadius k)

private theorem detection_bound {x y z r e t a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r)
    (he : x + z = 1) (ht : z ≤ 1/2 + r*t) (ha : a ≤ 16*y)
    (hg : t ≤ a + e) (hs : 4*r*e < 1) : 1 ≤ 4*(16*r+1)*(x+y) := by
  have h := mul_le_mul_of_nonneg_left (hg.trans (add_le_add ha le_rfl)) hr
  nlinarith only [hx,hy,he,ht,h,hs,mul_nonneg hr hx]

theorem circular_of_score_detector (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∃ K R : Polynomial ℕ, ∀ᶠ i in atTop,
      ∀ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        ∃ g, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (K.eval i) ∧
          ScoreDetector i f g (R.eval i)) : Circular := by
  apply circular_of_weak_density hl
  intro J
  obtain ⟨K,R,hR⟩ := h J
  obtain ⟨ε,hε,hs⟩ := affine_pseudorandom hl 0 K
  refine ⟨4*(16*R+1),?_⟩
  filter_upwards [hR,hs,eventually_small (scaled (4*R) hε)] with i hi hi' he
  intro f hf
  obtain ⟨g,hg,hd,ht⟩ := hi f hf
  rw [base_indicator] at ht
  have hp := hi' (fun _ ↦ 0) g (by
    rw [Polynomial.eval_zero]
    exact flat_plan i _ _ _) hg
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat,
    Polynomial.eval_one,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at he ⊢
  refine detection_bound ?_ ?_ (Nat.cast_nonneg _) (rotated_reject i f _ _) ht hd
    (sub_le_iff_le_add'.mp (abs_le.mp hp).2) he
  · unfold genuineReject
    apply Finset.expect_nonneg
    intro A _
    apply Finset.expect_nonneg
    intro s _
    apply Finset.expect_nonneg
    intro x _
    unfold flag
    split <;> norm_num
  · unfold density
    apply Finset.expect_nonneg
    intro X _
    unfold flag
    split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
