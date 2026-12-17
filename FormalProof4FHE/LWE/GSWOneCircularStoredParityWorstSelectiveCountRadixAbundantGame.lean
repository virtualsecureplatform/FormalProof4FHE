import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixDigitPeers

/-! # Finding any passing answer on a public prefix with many solutions -/

open OracleComp Matrix FormalProof4FHE.LWE
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "sig" => signal (native k) (publicSamples k)
attribute [local instance] response_dim
open Correction.Affine.Rigidity.Public.Rows.Projection
open Correction.Affine.Rigidity.Public (swap)
open GSWMixedStoredView TFHE.NoiseBounds
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash

variable (f : Guess k) (s : Secret k) (A : Table k) (b : Body k) (W : Columns k)
variable (P : Polynomial ℕ)

noncomputable def abundantRate :=
  expectation ($ᵗ AType) fun X ↦ expectation err fun e ↦
    expectation ($ᵗ Secret k) fun t ↦
      if publicCheck k f t X e ∧ 2^(scale k^5) ≤ (matchesDigits k t X e).card
      then (1:ℝ) else 0

theorem reorder_check :
    checkRate k f = expectation ($ᵗ AType) fun X ↦ expectation err fun e ↦
      expectation ($ᵗ Secret k) fun t ↦ if publicCheck k f t X e then (1:ℝ) else 0 := by
  rw [checkRate,swap ($ᵗ Secret k),swap ($ᵗ AType)]
  apply congrArg (expectation _)
  funext e
  rw [swap ($ᵗ Secret k)]

theorem abundant_upper : abundantRate k f ≤ checkRate k f := by
  rw [reorder_check]
  apply Span.mono_E
  intro X
  apply Span.mono_E
  intro e
  apply Span.mono_E
  intro t
  split_ifs <;> grind

theorem abundant_lower : ∀ᶠ j in Filter.atTop, ∀ F : Guess j,
    checkRate j F ≤ abundantRate j F + (1/2:ℝ)^j := by
  filter_upwards [many_pass] with j hj
  intro F
  rw [reorder_check,abundantRate,← expectation_const ($ᵗ Table j) ((1/2:ℝ)^j),
    ← expectation_add]
  apply Span.mono_E
  intro X
  rw [← expectation_const (ProbComp.sampleIID (count j) (fresh j)) ((1/2:ℝ)^j),
    ← expectation_add]
  apply prefix_mono
  intro e he
  refine le_trans ?_ (add_le_add le_rfl (hj X e he))
  rw [← expectation_add]
  apply Span.mono_E
  intro t
  split_ifs <;> grind

theorem circular_iff_abundant (hl : Hard depth) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j),
      (∀ j, Fits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (abundantRate j (F j))) := by
  rw [circular_iff_public_digits hl]
  constructor
  · intro h B F hf
    exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (abundant_upper j _)) (h B F hf)
  intro h B F hf
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (h B F hf) DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [abundant_lower] with j hj
  exact ENNReal.ofReal_le_ofReal (hj _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
