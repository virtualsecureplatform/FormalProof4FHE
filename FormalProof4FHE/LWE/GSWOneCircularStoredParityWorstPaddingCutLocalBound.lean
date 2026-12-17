import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutLocalIntersection

/-! # A conjunction bound with no common omitted block -/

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


def Checks (f : (Tr) → Bool) (U : Fin n → Finset (Fin N))
    (G : Fin n → Secret k → (Tr) → Bool) (budget : ℕ) :=
  ∀ j, (U j).card = hiddenSize k ∧ RequiresCheck k f (U j) (G j) ∧
    ∀ t, Builds (Src) {G j t} budget

theorem joint_bound (hl : Hard dimension) (K : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ n (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool)
        (U : Fin n → Finset (Fin (dimension i)))
        (G : Fin n → Secret i → ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        Checks i f U G (K.eval i) →
        1 - jointMass i U G ≤ (n : ℝ) * (genuineReject i f (coarseUnit i) (rootRadius i) + ε i) := by
  obtain ⟨ε,hε,h⟩ := check_bound hl K
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi n f U G hc
  refine (joint_lower i U G).trans ?_
  have he (r : ℝ) : (n : ℝ)*r = ∑ _ : Fin n, r := by simp
  rw [he]
  apply Finset.sum_le_sum
  intro j _
  obtain ⟨hu,hr,hg⟩ := hc j
  exact hi f _ _ hu hr hg

theorem conjunction_bound (hl : Hard dimension) (K : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ n (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool)
        (U : Fin n → Finset (Fin (dimension i)))
        (G : Fin n → Secret i → ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        (∀ j, (U j).card = hiddenSize i) →
        (∀ j t, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {G j t} (K.eval i)) →
        (∀ s X, candidateTest i f s X = allChecks i U G s X) →
        1 - density f ≤ (n : ℝ) * (genuineReject i f (coarseUnit i) (rootRadius i) + ε i) := by
  obtain ⟨ε,hε,h⟩ := joint_bound hl K
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi n f U G hu hg he
  rw [← conjunction_mass i f U G he]
  apply hi
  intro j
  refine ⟨hu j,?_,hg j⟩
  intro s X hx
  rw [he,allChecks,decide_eq_true_eq] at hx
  exact hx j

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
