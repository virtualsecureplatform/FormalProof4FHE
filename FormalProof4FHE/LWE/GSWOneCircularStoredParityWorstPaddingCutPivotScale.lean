import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPivotMaximum

/-! # A growing allowance for each remaining public shift -/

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


def allowance (i : ℕ) := Fintype.card (Edge i) / (8 * Amplify.dim i ^ 2)

theorem grows : Tendsto allowance atTop atTop := by
  apply tendsto_atTop.2
  intro c
  filter_upwards [sparse_suffix (8*c)] with i hi'
  have hp : 0 < Amplify.dim i := by rw [Amplify.dim,dim_formula]; positivity
  rw [allowance,Nat.le_div_iff_mul_le (by positivity)]
  rwa [← mul_assoc,mul_comm c]

theorem fits (i : ℕ) : 8*allowance i*Amplify.dim i^2 ≤ Fintype.card (Edge i) := by
  rw [mul_comm 8,mul_assoc]
  exact Nat.div_mul_le_self _ _

def SmallShifts : Prop :=
  ∀ J : Polynomial ℕ, ∀ᶠ i in atTop, ∀ (l : Edge i)
    (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
    Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) →
    ∃ (U : Finset (Fin (dimension i))) (σ : Edge i ≃ Fin (Fintype.card (Edge i))),
      U.card = Amplify.dim i ∧ LastBlock i σ U ∧
      ∀ r : Fin (Fintype.card (Edge i)), insidePair i U (σ.symm r) →
        score i l σ g (coarseUnit i) (rootRadius i) r ≤
          allowance i * stepTolerance i / (Fintype.card (Edge i) : ℝ)

theorem circular_of_small_shifts (hl : Hard dimension) (hs : SmallShifts) : Circular := by
  apply circular_of_tail hl
  intro J
  filter_upwards [hs J] with i hi'
  intro l g hg
  obtain ⟨U,σ,hu,ho,hh⟩ := hi' l g hg
  exact ⟨U,σ,hu.ge,ho,suffix_small i l σ g _ _ U ho (allowance i)
    (by rw [hu]; exact fits i) hh⟩

attribute [local irreducible] score tailScore

theorem large_shift (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∃ᶠ i in atTop, ∃ (l : Edge i)
      (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
      Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) ∧
      ∀ (U : Finset (Fin (dimension i))) (σ : Edge i ≃ Fin (Fintype.card (Edge i))),
        U.card = Amplify.dim i → LastBlock i σ U →
        ∃ r : Fin (Fintype.card (Edge i)), insidePair i U (σ.symm r) ∧
          allowance i * stepTolerance i / (Fintype.card (Edge i) : ℝ) <
            score i l σ g (coarseUnit i) (rootRadius i) r := by
  obtain ⟨J,hJ⟩ := tail_obstruction hl hn
  refine ⟨J,hJ.mono ?_⟩
  rintro i ⟨l,g,hg,hh⟩
  refine ⟨l,g,hg,fun U σ hu ho ↦ ?_⟩
  by_contra! hs
  exact (hh U σ hu.ge ho).not_ge (suffix_small i l σ g _ _ U ho (allowance i)
    (by rw [hu]; exact fits i) hs)

end Pivot

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
