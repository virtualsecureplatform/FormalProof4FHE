import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSliceScoreSecurity

/-! # Centered scores on arbitrary candidate lists -/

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


noncomputable def kept (S : Finset (Secret k)) (f : (Rows) → Bool)
    (t : Secret k) (c : Vec) := if t ∈ S then shifted k (bitValue k f) t c else 0

theorem kept_centered (S : Finset (Secret k)) (f : (Rows) → Bool) :
    Centered k (kept k S f) := by
  intro t
  by_cases ht : t ∈ S
  · simpa only [kept,ite_true,ht] using shifted_centered k (bitValue k f) t
  simp [kept,ht]

theorem kept_bound (S : Finset (Secret k)) (f : (Rows) → Bool) :
    energy k (kept k S f) ≤ 𝔼 X, bitValue k f X := by
  have hb := bessel k (bitValue k f)
  rw [bit_second,← shifted_energy] at hb
  refine le_trans ?_ ((le_add_of_nonneg_left (sq_nonneg _)).trans hb)
  apply Finset.sum_le_sum
  intro t _
  apply Finset.expect_le_expect
  intro c _
  by_cases ht : t ∈ S
  · simp [kept,ht]
  simp [kept,ht,sq_nonneg]

noncomputable def listScore (S : Finset (Secret k)) (f : (Rows) → Bool) :=
  total k (kept k S f)

theorem list_sum (S : Finset (Secret k)) (f : (Rows) → Bool) (X : Rows) :
    listScore k S f X = ∑ t ∈ S, shifted k (bitValue k f) t (offset k t X) := by
  simp [listScore,total,kept]

theorem list_energy (S : Finset (Secret k)) (f : (Rows) → Bool) :
    (𝔼 X, (listScore k S f X)^2) ≤ 𝔼 X, bitValue k f X :=
  (total_square k _ (kept_centered k S f)).le.trans (kept_bound k S f)

theorem list_residual (S : Finset (Secret k)) (f : (Rows) → Bool)
    (s : Secret k) (hs : s ∈ S) (c : Vec) :
    sliceMean k (fun X ↦ (listScore k S f X - 1)^2) s c ≤
      (1 - sliceMean k (bitValue k f) s (c + productBit k s)) +
        4 * (𝔼 X, bitValue k f X) := by
  have hv := (slice_square_le k _ (kept_centered k S f) s c).trans
    (add_le_add le_rfl (kept_bound k S f))
  have ht := slice_total k _ (kept_centered k S f) s c
  have he : kept k S f s c = sliceMean k (bitValue k f) s (c + productBit k s) -
      (𝔼 X, bitValue k f X) := by simp [kept,hs,shifted,deviations]
  let p := sliceMean k (bitValue k f) s (c + productBit k s)
  let m := 𝔼 X, bitValue k f X
  have hp : 0 ≤ p := Finset.expect_nonneg fun _ _ ↦ by unfold bitValue flag; split <;> norm_num
  have hq : p ≤ 1 := Finset.expect_le Finset.univ_nonempty fun _ _ ↦ by
    unfold bitValue flag; split <;> norm_num
  have hm : 0 ≤ m := Finset.expect_nonneg fun _ _ ↦ by unfold bitValue flag; split <;> norm_num
  have hn : m ≤ 1 := Finset.expect_le Finset.univ_nonempty fun _ _ ↦ by
    unfold bitValue flag; split <;> norm_num
  have hh : (p-m)^2 ≤ p + m := by nlinarith [mul_nonneg hp hm]
  rw [he] at hv ht
  unfold p m at hh
  unfold sliceMean at hv ht hh ⊢
  simp only [listScore,sub_sq,mul_one,one_pow,Finset.expect_add_distrib,
    Finset.expect_sub_distrib,← Finset.mul_expect,Finset.expect_const Finset.univ_nonempty,ht]
  linarith only [hv,hh]

end SliceScore

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
