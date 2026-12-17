import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPreferComparison

/-! # Allow a different missing block for each contribution to the score -/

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


noncomputable def rating (p : Panel k n) (s : Secret k) (Y : Tr) :=
  ∑ j, p.w j * signal k (p.v j) s Y

def Permitted (p : Panel k n) (π : Equiv.Perm (Secret k)) :=
  ∀ j, Exterior k (p.v j).U π

noncomputable def advantage (p : Panel k n) (π : Equiv.Perm (Secret k)) (s : Secret k) (Y : Tr) :=
  rating k p s Y - rating k p (π s) Y

theorem rating_range (p : Panel k n) (s : Secret k) (Y : Tr) :
    0 ≤ rating k p s Y ∧ rating k p s Y ≤ weight k p := by
  constructor
  · apply Finset.sum_nonneg
    intro j _
    unfold signal ballot flag
    dsimp only
    split <;> simp [p.pos]
  apply Finset.sum_le_sum
  intro j _
  unfold signal ballot flag
  dsimp only
  split <;> simp [p.pos]

theorem rating_gap (hl : Hard dimension) (K : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (p : Panel i (K.eval i)) (π : Equiv.Perm (Secret i)),
        Permitted i p π → actual i (advantage i p π) ≤ weight i p * ε i := by
  obtain ⟨ε,hε,h⟩ := signal_gap hl K
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi p π hp
  simp only [actual,advantage,rating,Finset.expect_sub_distrib,Finset.expect_sum_comm,
    ← Finset.mul_expect]
  rw [← Finset.sum_sub_distrib,weight,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (hi _ π (hp j)) (p.pos j)

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
