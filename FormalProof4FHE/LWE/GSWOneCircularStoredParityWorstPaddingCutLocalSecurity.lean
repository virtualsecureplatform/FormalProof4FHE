import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutLocalBound

/-! # A sufficient condition using one-sided checks on independent uniform data -/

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


def LocalGap :=
  ∀ J : Polynomial ℕ, ∃ K R : Polynomial ℕ, ∀ᶠ i in atTop,
    ∀ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
      Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
      ((R.eval i : ℕ):ℝ) * SliceScore.densityLoss i f < 1 →
      ∃ (U : Fin (R.eval i) → Finset (Fin (dimension i)))
        (G : Fin (R.eval i) → Secret i → ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        Checks i f U G (K.eval i) ∧ 1 ≤ ((R.eval i : ℕ):ℝ) * (1 - jointMass i U G)

private theorem gap_transfer {r x y e t : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : 2*r*r*e < 1) (h : r*(x+y) < 1 → t ≤ r*(x+e) ∧ 1 ≤ r*t) :
    1 ≤ (r+2*r*r)*(x+y) := by
  by_cases ha : r*(x+y) < 1
  · obtain ⟨ht,hp⟩ := h ha
    linarith only [mul_le_mul_of_nonneg_left ht hr,hp,he,
      mul_nonneg hr (add_nonneg hx hy),mul_nonneg (sq_nonneg r) hy]
  linarith only [le_of_not_gt ha,mul_nonneg (sq_nonneg r) (add_nonneg hx hy)]

theorem circular_of_local_gap (hl : Hard dimension) (h : LocalGap) : Circular := by
  apply circular_of_weak_density hl
  intro J
  obtain ⟨K,R,hR⟩ := h J
  obtain ⟨ε,hε,hs⟩ := joint_bound hl K
  refine ⟨R+2*R*R,?_⟩
  filter_upwards [hR,hs,eventually_small (scaled (2*R*R) hε)] with i hi ht he
  intro f hf
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at he ⊢
  have hx : 0 ≤ genuineReject i f (coarseUnit i) (rootRadius i) :=
    Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦
      Finset.expect_nonneg fun _ _ ↦ by unfold flag; split <;> norm_num
  have hy : 0 ≤ density f := Finset.expect_nonneg fun _ _ ↦ by unfold flag; split <;> norm_num
  by_cases ha : ((R.eval i : ℕ):ℝ) * SliceScore.densityLoss i f < 1
  · obtain ⟨U,G,hc,hp⟩ := hi f hf ha
    exact gap_transfer (Nat.cast_nonneg _) hx hy he (fun _ ↦ ⟨ht _ f U G hc,hp⟩)
  exact gap_transfer (t := 0) (Nat.cast_nonneg _) hx hy he (fun hh ↦ (ha hh).elim)

theorem local_obstruction (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∀ K R : Polynomial ℕ, ∃ᶠ i in atTop,
      ∃ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) ∧
        ((R.eval i : ℕ):ℝ) * SliceScore.densityLoss i f < 1 ∧
        ∀ (U : Fin (R.eval i) → Finset (Fin (dimension i)))
          (G : Fin (R.eval i) → Secret i → ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
          Checks i f U G (K.eval i) → ((R.eval i : ℕ):ℝ) * (1 - jointMass i U G) < 1 := by
  have h : ¬LocalGap := fun hg ↦ hn (circular_of_local_gap hl hg)
  unfold LocalGap at h
  push Not at h
  exact h

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
