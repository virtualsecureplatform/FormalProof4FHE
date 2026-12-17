import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutUnitTop

/-! # A criterion for arbitrary changes of one unit per high body -/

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

def CoversBumps (f a : (PairRows) → Bool) :=
  ∀ X z, f (bumpBody k X z) ≠ f X → a X = true

noncomputable def deletedAccept (f : (PairRows) → Bool) (d b : ℕ) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    flag (f (deletePair k s (coarseView k d A s (integerBox k b x))) = true)

theorem deleted_pseudorandom (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        |deletedAccept i f (coarseUnit i) (rootRadius i) - density f| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := affine_pseudorandom hl 0 J
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi' f hf
  have hp : PlanSize i (u := carryMod i) (lowLength i) (upperLength i)
      ((0 : Polynomial ℕ).eval i) (fun _ ↦ 0) := by
    rw [Polynomial.eval_zero]
    exact flat_plan i _ _ _
  have ht (s : Secret i) (X : ShortRows i (carryMod i) × ShortRows i (radixSize i)) :
      respond i (fun _ ↦ 0) s X = X := by simp [respond,planValue]
  simpa only [affineAccept,deletedAccept,ht] using hi' _ f hp hf

private theorem unit_mean_abs {α : Type} [Fintype α] (F G : α → ℝ)
    (h : ∀ x, |F x| ≤ G x) : |𝔼 x, F x| ≤ 𝔼 x, G x := by
  apply abs_le.mpr
  constructor
  · rw [← Finset.expect_neg_distrib]
    exact Finset.expect_le_expect fun x _ ↦ (abs_le.mp (h x)).1
  exact Finset.expect_le_expect fun x _ ↦ (abs_le.mp (h x)).2

theorem covered_gap (f a : (PairRows) → Bool) (d b : ℕ) (h : CoversBumps k f a) :
    |1 - genuineReject k f d b - deletedAccept k f d b| ≤ deletedAccept k a d b := by
  have hpt (s : Secret k) (X : PairRows) :
      |1 - flag (f X = false) - flag (f (deletePair k s X) = true)| ≤
        flag (a (deletePair k s X) = true) := by
    by_cases he : f X = f (deletePair k s X)
    · rw [he]
      cases f (deletePair k s X) <;> simp [flag] <;> split <;> norm_num
    have ha := h (deletePair k s X) (productPattern k s) (by rw [bump_products]; exact he)
    rw [ha]
    unfold flag
    simp only [ite_true]
    split <;> split <;> norm_num
  unfold genuineReject deletedAccept
  rw [← Finset.expect_const (Finset.univ_nonempty (α := PairMasks)) (1:ℝ),
    ← Finset.expect_sub_distrib,← Finset.expect_sub_distrib]
  apply unit_mean_abs
  intro A
  rw [← Finset.expect_const (Finset.univ_nonempty (α := Secret k)) (1:ℝ),
    ← Finset.expect_sub_distrib,← Finset.expect_sub_distrib]
  apply unit_mean_abs
  intro s
  rw [← Finset.expect_const (Finset.univ_nonempty (α := Edge k → Fin (2*b+1))) (1:ℝ),
    ← Finset.expect_sub_distrib,← Finset.expect_sub_distrib]
  exact unit_mean_abs _ _ (fun x ↦ hpt s _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
