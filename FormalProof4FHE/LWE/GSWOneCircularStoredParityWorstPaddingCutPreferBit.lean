import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPreferLoss

/-! # Quantitative error for any supported bit, without a circuit bound on that bit -/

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


private theorem charge_bit {x p r w e t : ℝ}
    (hx : 0 ≤ x) (hp : 0 ≤ p) (hw : 0 ≤ w) (hr : w ≤ r)
    (he : 2*p*r*e < 1) (ht : 1 ≤ p*t) (hc : t ≤ w*e + (1+w)*x) :
    1 ≤ 2*p*(1+r)*x := by
  have hh : 2*p*w*e < 1 := by
    by_cases h : 0 ≤ e
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hr (by positivity)) h) he
    exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge h))
      zero_lt_one
  linarith only [hh,ht,mul_le_mul_of_nonneg_left hc hp,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr hx) hp]

theorem supported_error (hl : Hard dimension) (K R P : Polynomial ℕ) :
    ∀ᶠ i in atTop, ∀ (o : Fin (dimension i))
      (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool)
      (p : Panel i (K.eval i)) π M, weight i p ≤ ((R.eval i : ℕ):ℝ) →
      SupportsBit i p π o f M →
      1 ≤ ((P.eval i : ℕ):ℝ) * actual i (fun _ ↦ M) →
      1 ≤ 2 * ((P.eval i : ℕ):ℝ) * (1+((R.eval i : ℕ):ℝ)) * bitLoss i o f := by
  obtain ⟨ε,hε,hs⟩ := rating_gap hl K
  filter_upwards [hs,eventually_small (scaled (2*P*R) hε)] with i hi he
  intro o f p π M hr h ht
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_ofNat] at he
  have hw : 0 ≤ weight i p := Finset.sum_nonneg (fun j _ ↦ p.pos j)
  refine charge_bit ?_ (Nat.cast_nonneg _) hw hr he ht
    ((margin_cost i p π o f M h).trans (add_le_add (hi p π h.1) le_rfl))
  simp only [bitLoss,actual]
  exact Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦
    Finset.expect_nonneg fun _ _ ↦ by unfold flag; split <;> norm_num

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
