import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPinMean

/-! # Decision security for low-dependent affine plans chosen by secret bits -/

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

local notation "Pad" => Edge k → Fin N → Z
local notation "Pins" => Fin N → Bool

private theorem pin_abs_mean {β : Type} [Fintype β] [Nonempty β] (g : β → ℝ)
    (t δ : ℝ) (h : ∀ x, |g x - t| ≤ δ) : |(𝔼 x, g x) - t| ≤ δ := by
  rw [← Finset.expect_const (Finset.univ_nonempty (α := β)) t,← Finset.expect_sub_distrib]
  exact abs_le.mpr ⟨Finset.le_expect Finset.univ_nonempty (fun x _ ↦ (abs_le.mp (h x)).1),
    Finset.expect_le Finset.univ_nonempty (fun x _ ↦ (abs_le.mp (h x)).2)⟩

theorem pin_comparison {α : Type} [Fintype α] (C : PinPartition k α m)
    (P : α → LowPlan k u) (f : (PairRows) → Bool) (d b : ℕ) (δ : ℝ)
    (hh : ∀ a (Y : ShortRows k D), |affineAccept k (offsetPlan k (P a) Y) f d b -
      density f| ≤ δ)
    (hl : ∀ Y : ShortRows k D, |affineAccept k (fun _ ↦ Y) f d b - density f| ≤ δ) :
    |partitionAccept k C P f d b - deletedAccept k f d b| ≤ (Fintype.card α:ℝ)*(2*δ) := by
  rw [partition_difference]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _ : α, 2*δ) (Finset.sum_le_sum ?_) (by simp)
  intro a _
  rw [two_mul]
  refine (abs_sub_le _ (density f) _).trans (add_le_add ?_ ?_)
  · exact pin_abs_mean _ _ _ (fun _ ↦ hh a _)
  rw [abs_sub_comm]
  exact pin_abs_mean _ _ _ (fun _ ↦ hl _)

theorem partition_pseudorandom (hl : Hard dimension) (M K J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ {α : Type} [Fintype α] {m : ℕ} (C : PinPartition i α m)
        (P : α → LowPlan i (carryMod i))
        (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        Fintype.card α ≤ M.eval i →
        (∀ a, PlanSize i (lowLength i) (upperLength i) (K.eval i) (P a)) →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        |partitionAccept i C P f (coarseUnit i) (rootRadius i) - density f| ≤ ε i := by
  obtain ⟨δ,hδ,h⟩ := affine_pseudorandom hl (padCost K) J
  obtain ⟨η,hη,he⟩ := deleted_pseudorandom hl J
  refine ⟨_,negligible_ofReal_add (scaled M (scaled 2 hδ)) hη,?_⟩
  filter_upwards [h,he,eventually_ge_atTop 1] with i hi' ht hk
  intro α _ m C P f hc hp hf
  have hu (Y : ShortRows i (radixSize i)) :=
    hi' (fun _ ↦ Y) f (by
      have h0 := flat_plan i (u := carryMod i) (lowLength i) (upperLength i) Y
      exact ⟨fun j x ↦ (h0.1 j x).budget (Nat.zero_le _),
        fun j ↦ (h0.2 j).budget (Nat.zero_le _)⟩) hf
  have hd : 0 ≤ δ i := (abs_nonneg _).trans (hu 0)
  refine (abs_sub_le _ (deletedAccept i f (coarseUnit i) (rootRadius i)) _).trans
    (add_le_add ?_ (ht f hf))
  rw [Polynomial.eval_ofNat,Nat.cast_ofNat]
  exact (pin_comparison i C P f _ _ (δ i)
    (fun a Y ↦ hi' _ f (offset_size i hk K _ Y (hp a)) hf) hu).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
