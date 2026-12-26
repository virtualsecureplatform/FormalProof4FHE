import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutVoteSecurity

/-! # A ranking criterion for the original fresh GSW game -/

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

local notation "Delta" => Edge k → Z
local notation "Input" => Secret k → (Tr) → ℝ
namespace Blur


attribute [local irreducible] SliceScore.densityLoss trial deficit weight

theorem ranked_lower (hl : Hard dimension) (J K R : Polynomial ℕ) :
    ∀ᶠ i in atTop, ∀ (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
      Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
      ∀ p : Panel i (K.eval i), weight i p ≤ ((R.eval i : ℕ):ℝ) → RanksBodies i p f →
        1 < 2*(1+weight i p)*SliceScore.densityLoss i f := by
  filter_upwards [panel_bound hl J K R 2] with i hi
  intro f hf p hp hr
  obtain ⟨z,hz⟩ := hi f hf
  have ht := hz p hp
  rw [deficit_zero i p f z hr,Polynomial.eval_ofNat,Nat.cast_ofNat] at ht
  linarith only [ht]

def WeakRanking :=
  ∀ J : Polynomial ℕ, ∃ K R P : Polynomial ℕ, ∀ᶠ i in atTop,
    ∀ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
      Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
      2 * ((P.eval i : ℕ):ℝ) * (1+((R.eval i : ℕ):ℝ)) * SliceScore.densityLoss i f < 1 →
      ∀ z, ∃ p : Panel i (K.eval i), weight i p ≤ ((R.eval i : ℕ):ℝ) ∧
        1 ≤ ((P.eval i : ℕ):ℝ) * (1 - trial i 0 (deficit i p f z))

theorem circular_of_ranking (hl : Hard dimension) (h : WeakRanking) : Circular := by
  apply circular_of_weak_density hl
  intro J
  obtain ⟨K,R,P,hR⟩ := h J
  refine ⟨2*P*(1+R),?_⟩
  filter_upwards [hR,panel_bound hl J K R (2*P)] with i hi ht
  intro f hf
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_ofNat,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  rw [← SliceScore.densityLoss]
  by_contra! ha
  obtain ⟨z,hz⟩ := ht f hf
  obtain ⟨p,hp,hh⟩ := hi f hf ha z
  have he := hz p hp
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_ofNat] at he
  have hd : 0 ≤ SliceScore.densityLoss i f := by
    rw [SliceScore.densityLoss]
    apply add_nonneg
    · exact Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦
        Finset.expect_nonneg fun _ _ ↦ by unfold flag; split <;> norm_num
    exact Finset.expect_nonneg fun _ _ ↦ by unfold flag; split <;> norm_num
  have hc := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hd)
    (Nat.cast_nonneg (α := ℝ) (P.eval i))
  linarith only [ha,hh,he,hc]

theorem ranking_obstruction (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∀ K R P : Polynomial ℕ, ∃ᶠ i in atTop,
      ∃ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) ∧
        2 * ((P.eval i : ℕ):ℝ) * (1+((R.eval i : ℕ):ℝ)) * SliceScore.densityLoss i f < 1 ∧
        ∃ z, ∀ p : Panel i (K.eval i), weight i p ≤ ((R.eval i : ℕ):ℝ) →
          ((P.eval i : ℕ):ℝ) * (1 - trial i 0 (deficit i p f z)) < 1 := by
  have h : ¬WeakRanking := fun hr ↦ hn (circular_of_ranking hl hr)
  unfold WeakRanking at h
  push Not at h
  exact h

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
