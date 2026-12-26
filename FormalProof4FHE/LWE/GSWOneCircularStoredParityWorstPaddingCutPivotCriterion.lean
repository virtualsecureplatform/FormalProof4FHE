import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPivotTest

/-! # Security from the signed mean of a public test on the reduced transcript -/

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



namespace Pivot

local notation "Ranking" => Edge k ≃ Fin (Fintype.card (Edge k))
variable (j : Edge k) (π : Edge k ≃ Fin (Fintype.card (Edge k)))

attribute [local irreducible] score visible trimGap stepTolerance

theorem public_obstruction (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∃ᶠ i in atTop, ∃ (j : Edge i)
      (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
      Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) ∧
      ∀ σ : Edge i ≃ Fin (Fintype.card (Edge i)),
        stepTolerance i / (8 * (Fintype.card (Edge i) : ℝ)) <
          𝔼 r, score i j σ f (coarseUnit i) (rootRadius i) r := by
  obtain ⟨J,hJ⟩ := pair_obstruction hl hn
  refine ⟨J,(hJ.and_eventually (visible_bound hl J)).mono ?_⟩
  rintro i ⟨⟨l,g,hg,hh⟩,hb⟩
  refine ⟨l,g,hg,fun σ ↦ ?_⟩
  have hp : 0 < Fintype.card (Edge i) := Fintype.card_pos_iff.mpr ⟨l⟩
  have hx := public_sum i l σ g (coarseUnit i) (rootRadius i)
  have hy := hb l g hg σ
  have hp' : (0 : ℝ) < Fintype.card (Edge i) := Nat.cast_pos.mpr hp
  rw [div_lt_iff₀ (mul_pos (by norm_num) hp')]
  linarith only [hx,hy,hh]

def PublicStable : Prop :=
  ∀ J : Polynomial ℕ, ∀ᶠ i in atTop, ∀ (j : Edge i)
    (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
    Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
    ∃ σ : Edge i ≃ Fin (Fintype.card (Edge i)),
      (𝔼 r, score i j σ f (coarseUnit i) (rootRadius i) r) ≤
        stepTolerance i / (8 * (Fintype.card (Edge i) : ℝ))

theorem circular_of_public (hl : Hard dimension) (hs : PublicStable) : Circular := by
  by_contra hn
  obtain ⟨J,hJ⟩ := public_obstruction hl hn
  obtain ⟨i,⟨l,g,hg,hh⟩,hi'⟩ := (hJ.and_eventually (hs J)).exists
  obtain ⟨σ,ht⟩ := hi' l g hg
  exact (hh σ).not_ge ht

end Pivot

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
