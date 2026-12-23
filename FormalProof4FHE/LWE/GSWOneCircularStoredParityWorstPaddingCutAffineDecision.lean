import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAffineValidate

/-! # Public decision probabilities for genuine and affine high rows -/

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

noncomputable def genuineReject (f : (PairRows) → Bool) (d b : ℕ) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    flag (f (coarseView k d A s (integerBox k b x)) = false)

noncomputable def affineAccept (P : LowPlan k u) (f : (PairRows) → Bool) (d b : ℕ) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    flag (f (respond k P s (deletePair k s (coarseView k d A s (integerBox k b x)))) = true)

theorem genuine_complete (g : (PairRows) → Secret k) (d b : ℕ) :
    genuineReject k (validateLow k b g) d b ≤ coarseLoss k d g b := by
  apply Finset.expect_le_expect
  intro A _
  apply Finset.expect_le_expect
  intro s _
  apply Finset.expect_le_expect
  intro x _
  let X := coarseView k d A s (integerBox k b x)
  by_cases h : g X = s
  · have ht : validateLow k b g X = true := by
      unfold validateLow
      rw [h]
      exact decide_eq_true (low_complete k A s b x)
    change flag (validateLow k b g X = false) ≤ flag (g X ≠ s)
    simp [flag,ht,h]
  change flag (validateLow k b g X = false) ≤ flag (g X ≠ s)
  simp only [flag,ite_eq_left h]
  split <;> norm_num

theorem affine_sound (hk : 3 ≤ k) (P : LowPlan k u) (g : (PairRows) → Secret k)
    (d b : ℕ) (hb : (2*b+1)*2 ≤ u) :
    affineAccept k P (validateLow k b g) d b ≤ planCoarseHit k P g d b + 2/(2:ℝ)^N := by
  unfold affineAccept planCoarseHit
  conv_lhs => rw [Finset.expect_comm]
  conv_rhs => lhs; rw [Finset.expect_comm]
  rw [← Finset.expect_const (Finset.univ_nonempty (α := Secret k)) (2/(2:ℝ)^N),
    ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  conv_lhs => rw [Finset.expect_comm]
  conv_rhs => lhs; rw [Finset.expect_comm]
  rw [← Finset.expect_const (Finset.univ_nonempty (α := Edge k → Fin (2*b+1))) (2/(2:ℝ)^N),
    ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro x _
  let f := fun A ↦ g (respond k P s (deletePair k s (coarseView k d A s (integerBox k b x))))
  refine le_trans ?_ (low_binding k hk b hb s (integerBox k b x) f)
  apply Finset.expect_le_expect
  intro A _
  change flag (decide (lowFits k b (f A) (carryView k A s (integerBox k b x)).1) = true) ≤ _
  simp only [decide_eq_true_eq,le_refl]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
