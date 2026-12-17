import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPinCancel

/-! # Averaging the subcube identity over the joint transcript -/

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

variable {α : Type}

noncomputable def partitionAccept (C : PinPartition k α m) (P : α → LowPlan k u)
    (f : (PairRows) → Bool) (d b : ℕ) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    flag (f (respond k (P (C.index s)) s
      (deletePair k s (coarseView k d A s (integerBox k b x)))) = true)

private theorem swap_pad (Q : (Edge k → Fin m → Z) → LowPlan k u)
    (f : (PairRows) → Bool) (d b : ℕ) :
    (𝔼 R, affineAccept k (Q R) f d b) =
      𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1), 𝔼 R,
        flag (f (respond k (Q R) s
          (deletePair k s (coarseView k d A s (integerBox k b x)))) = true) := by
  unfold affineAccept
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro A _
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro s _
  rw [Finset.expect_comm]

theorem partition_difference [Fintype α] (C : PinPartition k α m) (P : α → LowPlan k u)
    (f : (PairRows) → Bool) (d b : ℕ) :
    partitionAccept k C P f d b - deletedAccept k f d b =
    ∑ a, ((𝔼 R, affineAccept k (offsetPlan k (P a)
      (pinRandom k (C.locations a) (C.value a) R)) f d b) -
      𝔼 R, affineAccept k (fun _ ↦ pinRandom k (C.locations a) (C.value a) R) f d b) := by
  unfold partitionAccept deletedAccept
  simp only [swap_pad,← Finset.expect_sub_distrib,← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro A _
  apply Finset.expect_congr rfl
  intro s _
  apply Finset.expect_congr rfl
  intro x _
  rw [Finset.expect_sum_comm]
  simp only [Finset.expect_sub_distrib]
  exact pin_partition_sum k C P s _ (fun X ↦ flag (f X = true))

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

noncomputable def padCost (K : Polynomial ℕ) :=
  let r : Polynomial ℕ := 2*(Polynomial.X+1)
  K+r*(4*r+2)

omit [NeZero u] in
theorem offset_size (hk : 1 ≤ k) (K : Polynomial ℕ) (P : LowPlan k u) (Y : ShortRows k D)
    (hp : PlanSize k (lowLength k) (upperLength k) (K.eval k) P) :
    PlanSize k (lowLength k) (upperLength k) ((padCost K).eval k) (offsetPlan k P Y) := by
  have hr : D = 2^(upperLength k) := by
    unfold Disclosure.Selective.Counts.radixSize
    rw [Disclosure.Selective.Counts.high_width k hk]
    rfl
  have he : (padCost K).eval k = K.eval k + 0 + adder (upperLength k) := by
    simp [padCost,upperLength,adder]
  rw [he]
  exact ⟨fun j i ↦ plus hr (hp.1 j i) (constant ((Y j).1 i)),
    fun j ↦ plus hr (hp.2 j) (constant ((Y j).2))⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
