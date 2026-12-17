import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutStrideBias

/-! # Exact Boolean prediction probability for every secret parity -/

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


noncomputable def strideHit (j : Edge k) (w : Fin N → ℕ) (g : (PairRows) → Bool)
    (d b : ℕ) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    flag (g (trimmed k (pairEnds k j) s (coarseView k d A s (integerBox k b x))) =
      decide (strideSum k w s % 2 = 0))

theorem stride_hit_pair (j : Edge k) (w : Fin N → ℕ) (g h : (PairRows) → Bool)
    (d b : ℕ) :
    strideHit k j w g d b + strideHit k j w (fun X ↦ !(h X)) d b =
      1 + (strideBias k j w g d b - strideBias k j w h d b) := by
  simp only [strideHit,strideBias,← Finset.expect_add_distrib,← Finset.expect_sub_distrib]
  rw [← Finset.expect_const (Finset.univ_nonempty (α := PairMasks)) (1:ℝ),
    ← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro A _
  rw [← Finset.expect_const (Finset.univ_nonempty (α := Secret k)) (1:ℝ),
    ← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro s _
  rw [← Finset.expect_const (Finset.univ_nonempty (α := Edge k → Fin (2*b+1))) (1:ℝ),
    ← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro x _
  generalize trimmed k _ _ _ = X
  by_cases he : strideSum k w s % 2 = 0 <;> cases g X <;> cases h X <;>
    norm_num [weightSign,flag,he]

noncomputable def strideSuccess (j : Edge k) (w : Fin N → ℕ) (f : (PairRows) → Bool)
    (d b r : ℕ) :=
  𝔼 t : Z,
    let g := strideTest k j w f (2^r) (2*2^r*t)
    let h := strideTest k j w f (2^r) (2*2^r*t+2^r)
    let S := slide k (u := u) (Pi.single j 1)
    (strideHit k j w g d b + strideHit k j w (fun X ↦ !((g ∘ S) X)) d b +
      (strideHit k j w (h ∘ S) d b + strideHit k j w (fun X ↦ !(h X)) d b)) / 4

theorem stride_success_eq (j : Edge k) (w : Fin N → ℕ) (f : (PairRows) → Bool)
    (d b r : ℕ) :
    strideSuccess k j w f d b r = 1/2 + strideComponent k j f d b r / 4 := by
  rw [stride_identity k j w,Finset.expect_div,
    ← Finset.expect_const (Finset.univ_nonempty (α := Z)) ((1:ℝ)/2),
    ← Finset.expect_add_distrib]
  unfold strideSuccess
  apply Finset.expect_congr rfl
  intro t _
  simp only [stride_hit_pair,strideDiff]
  ring

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
