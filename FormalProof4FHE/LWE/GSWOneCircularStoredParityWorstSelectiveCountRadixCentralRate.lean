import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixShortRecord

/-! # Recovery after excluding large deviations of the counts -/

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
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "MP" => matrixMaskProblem N D M (RecursiveQuadraticParameters.narrow k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)


open Correction.Affine.Lossy.Gates
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic



open GSWMixedStoredView
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
open Correction.Affine.Rigidity.Public (swap)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "secrets" => ($ᵗ Secret k)
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "sig" => signal (native k) (publicSamples k)
attribute [local instance] response_dim

variable (G : Response k)


variable (s : Secret k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners.Combined.Active (ones ceiling concentration)
variable (C : Seed k)


noncomputable def tailAt :=
  expectation (seeds k) fun Y ↦ if central k s Y then (0:ℝ) else 1

noncomputable def centralAt :=
  expectation ($ᵗ HType) fun H ↦ expectation (seeds k) fun Y ↦
    expectation Z fun E ↦ expectation err fun e ↦
      if central k s Y ∧
        f (save (embedRows k Y * H + E,liftRecord k (counts k Y s) ᵥ* H + e)) = s
        then (1:ℝ) else 0

theorem central_pos : 0 ≤ centralAt k f s := by
  conv_lhs => rw [← expectation_const ($ᵗ HType) (0:ℝ)]
  apply Span.mono_E
  intro H
  conv_lhs => rw [← expectation_const (seeds k) (0:ℝ)]
  apply Span.mono_E
  intro Y
  conv_lhs => rw [← expectation_const Z (0:ℝ)]
  apply Span.mono_E
  intro E
  conv_lhs => rw [← expectation_const err (0:ℝ)]
  apply Span.mono_E
  intro e
  split <;> norm_num

theorem restrict_center : packedAt k f s ≤ tailAt k s + centralAt k f s := by
  rw [← expectation_const ($ᵗ HType) (tailAt k s),centralAt,← expectation_add]
  apply Span.mono_E
  intro H
  rw [tailAt,← expectation_add]
  apply Span.mono_E
  intro Y
  rw [← expectation_const Z (if central k s Y then (0:ℝ) else 1),← expectation_add]
  apply Span.mono_E
  intro E
  rw [← expectation_const err (if central k s Y then (0:ℝ) else 1),← expectation_add]
  apply Span.mono_E
  intro e
  split_ifs <;> grind

theorem tail_bound (hk : 1 ≤ k) :
    (expectation secrets (tailAt k)) ≤ ((D:ℝ)+1) * (2*(1/2:ℝ)^k) := by
  unfold tailAt
  rw [swap secrets]
  conv_rhs => rw [← expectation_const (seeds k) (_ * _)]
  exact Span.mono_E _ fun Y ↦ center_bound k Y hk

noncomputable def tailPoly : Polynomial ℕ := ((Polynomial.X + 1)^3 + 1)*2

theorem tail_small : negligible (fun j ↦ ENNReal.ofReal
    (expectation ($ᵗ Secret j) (tailAt j))) := by
  refine negligible_of_eventuallyLE ?_ (scaled tailPoly DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [Filter.eventually_ge_atTop 1] with j hj
  apply ENNReal.ofReal_le_ofReal
  refine (tail_bound j hj).trans ?_
  simp only [tailPoly,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,Nat.cast_ofNat,Nat.cast_pow,size,scale,mul_assoc]
  exact le_rfl

theorem central_sum : (∑ t : Secret k, centralAt k f t) ≤ (bandCard k:ℝ) := by
  unfold centralAt
  simp_rw [← Span.sum_E]
  conv_rhs => rw [← expectation_const ($ᵗ HType) ((bandCard k:ℝ))]
  apply Span.mono_E
  intro H
  conv_rhs => rw [← expectation_const (seeds k) ((bandCard k:ℝ))]
  apply Span.mono_E
  intro C
  conv_rhs => rw [← expectation_const Z ((bandCard k:ℝ))]
  apply Span.mono_E
  intro E
  conv_rhs => rw [← expectation_const err ((bandCard k:ℝ))]
  apply Span.mono_E
  intro e
  exact central_total k f C (fun u ↦ save (embedRows k C * H + E,liftRecord k u ᵥ* H + e))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
