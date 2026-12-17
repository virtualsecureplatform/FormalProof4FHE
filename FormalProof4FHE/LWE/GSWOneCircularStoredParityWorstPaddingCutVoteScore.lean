import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutVoteFeature

/-! # Arbitrary finite mixtures of local votes with real weights -/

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

local notation "Delta" => Edge k → Z
local notation "Input" => Secret k → (Tr) → ℝ
namespace Blur


structure Panel (budget : ℕ) where
  count : ℕ
  v : Fin count → Voter k budget
  w : Fin count → ℝ
  pos : ∀ j, 0 ≤ w j

noncomputable def weight (p : Panel k n) := ∑ j, p.w j

noncomputable def votes (p : Panel k n) (s : Secret k) (X : Tr) :=
  ∑ j, p.w j * ballot k (p.v j) s X

theorem votes_range (p : Panel k n) (s : Secret k) (X : Tr) :
    0 ≤ votes k p s X ∧ votes k p s X ≤ weight k p := by
  constructor
  · apply Finset.sum_nonneg
    intro j _
    unfold ballot flag
    split <;> simp [p.pos]
  apply Finset.sum_le_sum
  intro j _
  unfold ballot flag
  split <;> simp [p.pos]

theorem votes_mean (p : Panel k n) (z : Delta) :
    trial k z (votes k p) = ∑ j, p.w j * trial k z (ballot k (p.v j)) := by
  simp only [trial,votes,Finset.expect_sum_comm,← Finset.mul_expect]

theorem votes_gap (hl : Hard dimension) (K : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (p : Panel i (K.eval i)) z,
        trial i 0 (votes i p) - trial i z (votes i p) ≤ weight i p * ε i := by
  obtain ⟨ε,hε,h⟩ := ballot_gap hl K
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi p z
  rw [votes_mean,votes_mean,← Finset.sum_sub_distrib,weight,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (hi _ _) (p.pos j)

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
