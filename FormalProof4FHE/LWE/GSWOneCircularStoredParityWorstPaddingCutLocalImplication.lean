import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutLocalShift

/-! # Every necessary check with an omitted block holds on independent inputs -/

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


def RequiresCheck (f : (PairRows) → Bool) (U : Finset (Fin N))
    (G : Secret k → (PairRows) → Bool) :=
  ∀ s X, candidateTest k f s X = true → G (maskOff k U s) X = true

theorem check_accept (f : (PairRows) → Bool) (U : Finset (Fin N))
    (G : Secret k → (PairRows) → Bool) (h : RequiresCheck k f U G) (d b : ℕ) :
    1 - genuineReject k f d b ≤ outerCoarse k U (fun _ _ ↦ 0) G d b := by
  rw [← rotated_reject k f d b,add_sub_cancel_left,base_rotated]
  unfold outerCoarse
  rw [Finset.expect_comm,Finset.expect_comm (s := (Finset.univ : Finset (PairMasks)))]
  apply Finset.expect_le_expect
  intro s _
  rw [Finset.expect_comm,Finset.expect_comm (s := (Finset.univ : Finset (PairMasks)))]
  apply Finset.expect_le_expect
  intro x _
  rw [full_mean]
  apply Finset.expect_le_expect
  intro A _
  unfold flag
  split
  · rename_i ht
    rw [ite_eq_left (h s _ ht)]
  split <;> norm_num

theorem check_bound (hl : Hard dimension) (K : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool)
        (U : Finset (Fin (dimension i)))
        (G : Secret i → ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.card = hiddenSize i → RequiresCheck i f U G →
        (∀ t, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {G t} (K.eval i)) →
        1 - outerDensity i U G ≤ genuineReject i f (coarseUnit i) (rootRadius i) + ε i := by
  obtain ⟨ε,hε,h⟩ := outer_coarse_upper_of_bound (sub_outer hl) 0 K
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi f U G hu hc hg
  have hh := (check_accept i f U G hc (coarseUnit i) (rootRadius i)).trans
    (hi U (fun _ _ ↦ 0) G hu (by rw [Polynomial.eval_zero]; exact fun _ ↦ flat_plan i _ _ _) hg)
  linarith only [hh]

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
