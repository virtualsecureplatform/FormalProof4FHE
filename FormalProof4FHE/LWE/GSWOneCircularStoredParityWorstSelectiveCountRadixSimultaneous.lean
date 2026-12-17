import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixShared

/-! # Large families of simultaneous recoveries on one compressed draw -/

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


open Tangent.Clique (guessAt)
open Interaction (Groups)
variable (Q : Polynomial ℕ)
local notation "factor" => (((Q.eval k : ℕ) : ℝ) + 1)

variable {l : ℕ} (tag : Secret k → Fin l → Bool) (m : ℕ)
variable (A : Table k) (b : Record k → Body k)


noncomputable def simultaneous :=
  expectation ($ᵗ HType) fun H ↦ expectation (seeds k) fun Y ↦
    expectation Z fun E ↦ expectation err fun e ↦
      sharedFraction k f Y Q tag m (embedRows k Y * H + E) (fun u ↦ liftRecord k u ᵥ* H + e)

noncomputable def excluded := ((D:ℝ)+1)*(2*(1/2:ℝ)^k) + (1/2:ℝ)^k

theorem excluded_small : negligible (fun j ↦ ENNReal.ofReal (excluded j)) := by
  unfold excluded
  refine negligible_ofReal_add ?_ DiscreteGaussianTail.half_pow_negligible
  refine negligible_of_le ?_ (scaled tailPoly DiscreteGaussianTail.half_pow_negligible)
  intro j
  apply ENNReal.ofReal_le_ofReal
  simp only [tailPoly,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,Nat.cast_ofNat,Nat.cast_pow,size,scale,mul_assoc]
  exact le_rfl

theorem simultaneous_le :
    simultaneous k f Q tag m ≤ packedRate k (relevant k f Q) := by
  rw [packed_form]
  apply Span.mono_E
  intro H
  apply Span.mono_E
  intro Y
  apply Span.mono_E
  intro E
  apply Span.mono_E
  intro e
  exact shared_le k f Y Q tag m (embedRows k Y * H + E) (fun u ↦ liftRecord k u ᵥ* H + e)

theorem packed_le_simultaneous (hk : 1 ≤ k) (hr : room k l m) :
    packedRate k (relevant k f Q) ≤ simultaneous k f Q tag m + excluded k := by
  rw [packed_form,simultaneous,← expectation_const ($ᵗ HType) (excluded k),← expectation_add]
  apply Span.mono_E
  intro H
  rw [← expectation_const (seeds k) (excluded k),← expectation_add]
  apply Span.mono_E
  intro Y
  rw [← expectation_const Z (excluded k),← expectation_add]
  apply Span.mono_E
  intro E
  rw [← expectation_const err (excluded k),← expectation_add]
  apply Span.mono_E
  intro e
  unfold excluded
  rw [← add_assoc]
  exact tagged_tape_bound k f Y Q tag m (embedRows k Y * H + E)
    (fun u ↦ liftRecord k u ᵥ* H + e) hk hr


theorem circular_iff_simultaneous (hl : Hard size)
    (L K : ℕ → ℕ) (T : ∀ j, Secret j → Fin (L j) → Bool)
    (hr : ∀ᶠ j in Filter.atTop, room j (L j) (K j)) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j),
      (∀ j, Fits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (simultaneous j (F j) Q (T j) (K j))) := by
  rw [circular_iff_below_quota Q hl]
  constructor
  · intro h B F hf
    refine negligible_of_le ?_ (negligible_ofReal_add (relevant_transfer Q hl B F hf)
      (h B F hf))
    intro j
    apply ENNReal.ofReal_le_ofReal
    refine (simultaneous_le j (F j) Q (T j) (K j)).trans ?_
    rw [abs_sub_comm]
    exact sub_le_iff_le_add.mp (le_abs_self _)
  intro h B F hf
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (relevant_transfer Q hl B F hf)
    (negligible_ofReal_add (h B F hf) excluded_small))
  filter_upwards [hr,Filter.eventually_ge_atTop 1] with j hj hj'
  apply ENNReal.ofReal_le_ofReal
  exact (sub_le_iff_le_add.mp (le_abs_self _)).trans
    (add_le_add le_rfl (packed_le_simultaneous j (F j) Q (T j) (K j) hj' hj))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
