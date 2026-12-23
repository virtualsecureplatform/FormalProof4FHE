import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixOutput

/-! # Conditional success with a fixed alternative circuit -/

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

noncomputable def linearAt :=
  expectation ($ᵗ AType) fun A ↦ expectation err fun e ↦
    if f (save (A,binaryEmbed s ᵥ* A + e)) = s then (1:ℝ) else 0

noncomputable def packedAt :=
  expectation ($ᵗ HType) fun H ↦ expectation (seeds k) fun C ↦
    expectation Z fun E ↦ expectation err fun e ↦
      if f (save (embedRows k C * H + E,liftRecord k (counts k C s) ᵥ* H + e)) = s
        then (1:ℝ) else 0

theorem linear_average :
    linearRate k G = expectation secrets (fun t ↦ linearAt k (G t) t) :=
  swap _ _ _

theorem packed_average :
    packedRate k G = expectation secrets (fun t ↦ packedAt k (G t) t) := by
  have he (A B : AType) : mix k allCols A B = A := by ext; simp [mix]
  have hb (a b : Body k) : joinBody k allCols a b = a := by ext; simp [joinBody]
  simp only [packedRate,compressed,he,hb,Affine.Lossy.check,PartialSearch.event,
    probOutput_pure,apply_ite ENNReal.toReal,ENNReal.toReal_one,ENNReal.toReal_zero,
    true_eq_decide_iff,strip_save,expectation_const,counts_eq,packedAt]
  rw [swap secrets]
  apply congrArg (expectation _)
  funext H
  rw [swap secrets]
  apply congrArg (expectation _)
  funext C
  rw [swap secrets]

theorem linear_pos : 0 ≤ linearAt k f s := by
  conv_lhs => rw [← expectation_const ($ᵗ AType) (0:ℝ)]
  apply Span.mono_E
  intro A
  conv_lhs => rw [← expectation_const err (0:ℝ)]
  apply Span.mono_E
  intro e
  split <;> norm_num

theorem packed_pos : 0 ≤ packedAt k f s := by
  conv_lhs => rw [← expectation_const ($ᵗ HType) (0:ℝ)]
  apply Span.mono_E
  intro H
  conv_lhs => rw [← expectation_const (seeds k) (0:ℝ)]
  apply Span.mono_E
  intro C
  conv_lhs => rw [← expectation_const Z (0:ℝ)]
  apply Span.mono_E
  intro E
  conv_lhs => rw [← expectation_const err (0:ℝ)]
  apply Span.mono_E
  intro e
  split <;> norm_num

theorem single_point (C : Seed k) (X : Record k → View k) :
    (∑ t : Secret k, if f (X (counts k C t)) = t then (1:ℝ) else 0) ≤ (2:ℝ)^(charge k) := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have hi : Set.InjOn (counts k C) (↑(Finset.univ.filter
      (fun t ↦ f (X (counts k C t)) = t)) : Set (Secret k)) := by
    intro a ha b hb he
    exact (Finset.mem_filter.mp ha).2.symm.trans
      ((congrArg (f ∘ X) he).trans (Finset.mem_filter.mp hb).2)
  rw [← Finset.card_image_of_injOn hi]
  exact_mod_cast (Finset.card_le_univ _).trans (record_card k)

theorem packed_total : (∑ t : Secret k, packedAt k f t) ≤ (2:ℝ)^(charge k) := by
  unfold packedAt
  simp_rw [← Span.sum_E]
  conv_rhs => rw [← expectation_const ($ᵗ HType) ((2:ℝ)^(charge k))]
  apply Span.mono_E
  intro H
  conv_rhs => rw [← expectation_const (seeds k) ((2:ℝ)^(charge k))]
  apply Span.mono_E
  intro C
  conv_rhs => rw [← expectation_const Z ((2:ℝ)^(charge k))]
  apply Span.mono_E
  intro E
  conv_rhs => rw [← expectation_const err ((2:ℝ)^(charge k))]
  apply Span.mono_E
  intro e
  exact single_point k f C (fun u ↦ save (embedRows k C * H + E,liftRecord k u ᵥ* H + e))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
