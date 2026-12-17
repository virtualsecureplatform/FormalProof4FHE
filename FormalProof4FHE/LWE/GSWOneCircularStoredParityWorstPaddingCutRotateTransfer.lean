import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRotateDensity

/-! # Sufficient mean-square transfer for the signed score -/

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


theorem base_bound (F G : Scores) (d b : ℕ) (h : ∀ X, F X ≤ G X) :
    baseMean k F d b ≤ baseMean k G d b := by
  apply Finset.expect_le_expect
  intro A _
  apply Finset.expect_le_expect
  intro s _
  exact Finset.expect_le_expect fun _ _ ↦ h _

theorem base_square (F : Scores) (d b : ℕ) :
    2 * baseMean k F d b ≤ 1 + baseMean k (fun X ↦ (F X)^2) d b := by
  have h := base_bound k (fun X ↦ 2 * F X) (fun X ↦ 1 + (F X)^2) d b
    (fun X ↦ by nlinarith only [sq_nonneg (F X - 1)])
  simpa only [baseMean,← Finset.mul_expect,Finset.expect_add_distrib,
    Finset.expect_const Finset.univ_nonempty] using h

private theorem square_transfer {x y z r a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r)
    (he : x + z = 1) (hb : 2*z ≤ 1+a) (ha : a ≤ 1/2 + r*y) :
    1 ≤ 4*(r+1)*(x+y) := by
  nlinarith only [hx,hy,he,hb,ha,mul_nonneg hr hx]

theorem circular_of_rotated_square (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∃ R : Polynomial ℕ, ∀ᶠ i in atTop,
      ∀ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        baseMean i (fun X ↦ (rotatedTest i f X)^2) (coarseUnit i) (rootRadius i) ≤
          1/2 + ((R.eval i : ℕ):ℝ) * (𝔼 X, (rotatedTest i f X)^2)) : Circular := by
  apply circular_of_weak_density hl
  intro J
  obtain ⟨R,hR⟩ := h J
  refine ⟨4*(R+1),hR.mono ?_⟩
  intro i hi f hf
  have ha := hi f hf
  rw [rotated_square] at ha
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat,
    Polynomial.eval_one,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  refine square_transfer ?_ ?_ (Nat.cast_nonneg _) (rotated_reject i f _ _)
    (base_square i _ _ _) ha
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
