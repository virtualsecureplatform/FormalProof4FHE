import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutCompleteSecurity

/-! # Range obstruction with simultaneous correctness for all high masks -/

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

namespace Blur


theorem coarse_le_high (d : ℕ) (g : (PairRows) → Secret k) (b : ℕ) :
    coarseLoss k d g b ≤ highRisk k d g b := by
  unfold coarseLoss highRisk
  apply Finset.expect_le_expect
  intro A _
  apply Finset.expect_le_expect
  intro s _
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  by_cases h : highComplete k d g b A s
  · have he (j : Edge k) : (integerBox k b x j).natAbs ≤ b := by
      unfold integerBox
      have := (x j).isLt
      omega
    have ht : g (coarseView k d A s (integerBox k b x)) = s := h A.2 _ he
    simp [flag,h,ht]
  simp only [flag,ite_eq_left h]
  split <;> norm_num

def CompleteRangeCriterion :=
  ∀ J : Polynomial ℕ, ∃ K R : Polynomial ℕ, ∀ᶠ i in atTop,
    ∀ g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Secret i,
      (∀ o, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i))
        {fun Y ↦ g Y o} (J.eval i)) →
      2 * ((R.eval i : ℕ):ℝ) * highRisk i (coarseUnit i) g (rootRadius i) < 1 →
      (∃ p : Finder i (K.eval i), 1 ≤ ((R.eval i : ℕ):ℝ) * findRate i g p) ∨
      (∃ v : Voter i (K.eval i), 1 ≤ ((R.eval i : ℕ):ℝ) * recognitionGap i g v)

attribute [local irreducible] coarseLoss highRisk findRate recognitionGap

theorem circular_of_complete_range (hl : Hard dimension) (h : CompleteRangeCriterion) : Circular := by
  apply circular_of_highRisk hl
  intro J
  obtain ⟨K,R,hR⟩ := h J
  obtain ⟨ε,hε,hs⟩ := find_bound hl J K
  obtain ⟨δ,hδ,hd⟩ := recognition_bound hl K
  refine ⟨2*R,?_⟩
  filter_upwards [hR,hs,eventually_small (scaled (2*R) hε),hd,
    eventually_small (scaled (2*R) hδ)] with i hi ht he hu hf
  intro g hg
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_ofNat] at he hf ⊢
  by_contra! ha
  have hc := coarse_le_high i (coarseUnit i) g (rootRadius i)
  rcases hi g hg ha with ⟨p,hp⟩ | ⟨v,hv⟩
  · linarith only [hp,ha,he,mul_le_mul_of_nonneg_left ((ht g hg p).trans (add_le_add hc le_rfl)) (Nat.cast_nonneg (α := ℝ) (R.eval i))]
  linarith only [hv,ha,hf,mul_le_mul_of_nonneg_left ((hu g v).trans (add_le_add hc le_rfl)) (Nat.cast_nonneg (α := ℝ) (R.eval i))]

theorem complete_range_obstruction (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∀ K R : Polynomial ℕ, ∃ᶠ i in atTop,
      ∃ g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Secret i,
        (∀ o, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i))
          {fun Y ↦ g Y o} (J.eval i)) ∧
        2 * ((R.eval i : ℕ):ℝ) * highRisk i (coarseUnit i) g (rootRadius i) < 1 ∧
        (∀ p : Finder i (K.eval i), ((R.eval i : ℕ):ℝ) * findRate i g p < 1) ∧
        (∀ v : Voter i (K.eval i), ((R.eval i : ℕ):ℝ) * recognitionGap i g v < 1) := by
  have h : ¬CompleteRangeCriterion := fun hc ↦ hn (circular_of_complete_range hl hc)
  unfold CompleteRangeCriterion at h
  push Not at h
  exact h

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
