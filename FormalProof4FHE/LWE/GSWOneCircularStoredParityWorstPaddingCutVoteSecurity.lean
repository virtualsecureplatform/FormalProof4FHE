import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutVoteLoss

/-! # One body shift defeats every light panel for a sparse separator -/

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


private theorem weighted_error {w r e t : ℝ} (hw : 0 ≤ w) (hr : w ≤ r)
    (ht : 0 ≤ t) (he : r*t*e < 1) : w*t*e < 1 := by
  by_cases h : 0 ≤ e
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hr ht) h) he
  exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hw ht) (le_of_not_ge h))
    zero_lt_one

attribute [local irreducible] genuineReject density trial deficit in
theorem panel_bound (hl : Hard dimension) (J K R P : Polynomial ℕ) :
    ∀ᶠ i in atTop, ∀ (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
      Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
      ∃ z, ∀ p : Panel i (K.eval i), weight i p ≤ ((R.eval i : ℕ):ℝ) →
        ((P.eval i : ℕ):ℝ) * (1 - trial i 0 (deficit i p f z) -
          (1+weight i p) * SliceScore.densityLoss i f) < 1 := by
  obtain ⟨ε,hε,hs⟩ := trial_small hl J
  obtain ⟨η,hη,hv⟩ := votes_gap hl K
  filter_upwards [hs,hv,eventually_small (scaled ((1+R)*(2*P)) hε),
    eventually_small (scaled (R*(2*P)) hη)] with i ht hu he hd
  intro f hf
  obtain ⟨z,hz⟩ := ht f hf
  refine ⟨z,?_⟩
  intro p hp
  have hw : 0 ≤ weight i p := Finset.sum_nonneg (fun j _ ↦ p.pos j)
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_ofNat,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at he hd
  have ha := weighted_error hw hp (by positivity) hd
  have hb := weighted_error (add_nonneg zero_le_one hw) (add_le_add (le_refl 1) hp)
    (by positivity) he
  have hh := loss_margin i p f z
  rw [trial_zero] at hh
  have hc := mul_le_mul_of_nonneg_left (hh.trans
    (add_le_add (add_le_add (le_refl _) (hu p z))
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hz) (add_nonneg zero_le_one hw))))
    (Nat.cast_nonneg (α := ℝ) (P.eval i))
  unfold SliceScore.densityLoss
  linarith only [ha,hb,hc]

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
