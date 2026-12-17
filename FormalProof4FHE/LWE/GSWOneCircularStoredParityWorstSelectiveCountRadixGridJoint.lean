import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixGridWitness

/-! # SIS witnesses independent of the random rounding offset -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Fragile (grid prime removed pairs mass altered)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable (s : Secret k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)

local notation "R" => ZMod (modulus k)
local notation "W" => GSWOneCircular.weight k
local notation "L" => GSWOneCircular.cutoff k


local notation "D" => radixSize k
local notation "S" => ZMod (radixSize k)
local notation "gwt" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "gshape" => shape (native k) N (publicSamples k)
open GSWBinaryRandomization (monomialValue)

local notation "φ" => GSWBinaryRandomization.signal gshape gwt (binaryEmbed s)
local notation "A₀" => Matrix (Fin N) (Fin M) S
local notation "b₀" => Fin M → S

local notation "I" => Option (Fin N)
local notation "E" => ProbComp.sampleIID M (fresh k)

local notation "SmallBatch" => BatchTranscript S N M

local notation "w" => (width k - L)
local notation "read" => unpack (native k) (publicSamples k)

open Correction.Affine.Rigidity.Public.Rows (rows index Coords available)
open Correction.Affine.Rigidity.Public.Rows.Projection
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash
local notation "r" => rows k
local notation "d₀" => depth k


local notation "V₀" => (Fin d₀ → S)
local notation "B₀" => Matrix (Fin N) (Fin d₀) S

open Correction.Affine.Rigidity.Public.Rows (narrowBox collisions count_bound enough Close)
open TFHE.NoiseBounds
local notation "Rad" => radius k

variable (g : RadixGuess k)

local notation "J" => (2 * radius k)
local notation "Z" => ZMod (2 * radius k)
local notation "U" => (Fin M → Z)
local notation "V" => (Fin M → Fin W)
local notation "wide" => wideRadius k
local notation "idealNoise" => ProbComp.sampleIID M (UniformInterval.draw (modulus k) wide)
local notation "cost₀" => GSWOneCircular.overhead M k

attribute [local instance] unit_modulus
open Correction.Affine.Rigidity.Public (swap)


variable (i : Fin (dimension k)) (z : Fin (count k) → ZMod (2 * radius k))

local notation "secrets" => ($ᵗ Secret k)
local notation "masks" => ($ᵗ (A₀))


local notation "col" => collisions (index k) Rad

noncomputable def gridExperiment (P : Columns k → (SmallBatch) → Prop) :=
  expectation ($ᵗ LowSeed k) fun H ↦ expectation secrets fun a ↦
    expectation ($ᵗ Columns k) fun C ↦ expectation ($ᵗ U) fun b ↦
      expectation masks fun A ↦
        let X := roundedKey k a A
        if P (gridMatrix k H (hideGrid k a b X) C) X then (1:ℝ) else 0

noncomputable def gridJoint :=
  gridExperiment k fun C X ↦ Solves k C (fullCandidate k g X)

set_option maxHeartbeats 800000 in
theorem grid_comparison (hk : 3 ≤ k) :
    gridWins k g ≤ gridJoint k g ∧ gridJoint k g ≤ gridWins k g + (1/2:ℝ)^k := by
  have hm : (expectation masks fun A ↦ col A) ≤ (1/2:ℝ)^k := by
    rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    exact low_margin k hk
  unfold gridWins gridJoint gridExperiment
  constructor
  · conv_lhs => rw [← expectation_const ($ᵗ LowSeed k) (expectation secrets _)]
    apply Span.mono_E
    intro H
    apply Span.mono_E
    intro a
    rw [← expectation_const ($ᵗ Columns k) (gridRate k a g)]
    apply Span.mono_E
    intro C
    rw [← expectation_const ($ᵗ U) (gridRate k a g)]
    apply Span.mono_E
    intro b
    apply Span.mono_E
    intro A
    simp only [recovers]
    split
    · next h => simp only [grid_witness k a g b A H C h,ite_true,le_refl]
    split <;> norm_num
  rw [← expectation_const secrets ((1/2:ℝ)^k),← expectation_add]
  conv_rhs => rw [← expectation_const ($ᵗ LowSeed k) (expectation secrets _)]
  apply Span.mono_E
  intro H
  apply Span.mono_E
  intro a
  rw [← expectation_const ($ᵗ Columns k) (gridRate k a g + _)]
  apply Span.mono_E
  intro C
  rw [← expectation_const ($ᵗ U) (gridRate k a g + _)]
  apply Span.mono_E
  intro b
  refine le_trans ?_ (add_le_add le_rfl hm)
  rw [gridRate,← expectation_add]
  apply Span.mono_E
  intro A
  have hn : 0 ≤ col A := by
    unfold collisions
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split <;> norm_num
  simp only [recovers]
  split
  · next h =>
      split
      · exact le_add_of_nonneg_right hn
      next he =>
        rw [zero_add]
        have ht := grid_necessary k g (roundedKey k a A) _ h
        have hx := low_separated k a (roundedKey k a A) _ (grid_correct k a A) ht (Ne.symm he)
        exact hx
  split <;> exact add_nonneg (by norm_num) hn

theorem failure_iff_grid_sis (hl : Hard dimension) :
    ¬Circular ↔ ∃ (P : Polynomial ℕ) (G : ∀ j, RadixGuess j),
      (∀ j, SmallFits j (G j) (P.eval j)) ∧
      ¬negligible (fun j ↦ ENNReal.ofReal (gridJoint j (G j))) := by
  rw [circular_iff_rounded hl,RoundedHard]
  push Not
  constructor
  · rintro ⟨P,G,hg,hn⟩
    refine ⟨P,G,hg,fun h ↦ hn (negligible_of_eventuallyLE ?_ h)⟩
    filter_upwards [Filter.eventually_ge_atTop 3] with j hj
    exact ENNReal.ofReal_le_ofReal (grid_comparison j (G j) hj).1
  rintro ⟨P,G,hg,hn⟩
  refine ⟨P,G,hg,fun h ↦ hn (negligible_of_eventuallyLE ?_
    (negligible_ofReal_add h DiscreteGaussianTail.half_pow_negligible))⟩
  filter_upwards [Filter.eventually_ge_atTop 3] with j hj
  exact ENNReal.ofReal_le_ofReal (grid_comparison j (G j) hj).2

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
