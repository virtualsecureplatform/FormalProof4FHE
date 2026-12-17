import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixBlocks

/-! # Full-key equivalence with simultaneous recovery in all chosen blocks -/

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



variable {r : ℕ} (tags : Fin r → BlockTest k)

noncomputable def blockRateAll :=
  expectation ($ᵗ HType) fun H ↦ expectation (seeds k) fun Y ↦
    expectation Z fun E ↦ expectation err fun e ↦
      allFraction k f Y Q (embedRows k Y * H + E) (fun u ↦ liftRecord k u ᵥ* H + e) tags

theorem block_rate_le :
    blockRateAll k f Q tags ≤ packedRate k (relevant k f Q) := by
  rw [packed_form]
  apply Span.mono_E
  intro H
  apply Span.mono_E
  intro Y
  apply Span.mono_E
  intro E
  apply Span.mono_E
  intro e
  exact all_le k f Y Q (embedRows k Y * H + E) (fun u ↦ liftRecord k u ᵥ* H + e) tags

theorem block_rate_lower (hk : 31 ≤ k) :
    packedRate k (relevant k f Q) ≤ blockRateAll k f Q tags + (r:ℝ)*excluded k := by
  rw [packed_form,blockRateAll,← expectation_const ($ᵗ HType) ((r:ℝ)*excluded k),← expectation_add]
  apply Span.mono_E
  intro H
  rw [← expectation_const (seeds k) ((r:ℝ)*excluded k),← expectation_add]
  apply Span.mono_E
  intro Y
  rw [← expectation_const Z ((r:ℝ)*excluded k),← expectation_add]
  apply Span.mono_E
  intro E
  rw [← expectation_const err ((r:ℝ)*excluded k),← expectation_add]
  apply Span.mono_E
  intro e
  exact list_bound_block k f Y Q (embedRows k Y * H + E)
    (fun u ↦ liftRecord k u ᵥ* H + e) tags hk

def readOutside (j : ℕ) (idx : Fin (outsideBits j) → Fin (dimension j)) : BlockTest j :=
  fun t ↦ t ∘ idx

theorem outside_agrees (idx : Fin (outsideBits k) → Fin N)
    (h : shared k f s C Q (readOutside k idx) m A b)
    (t : Secret k) (ht : t ∈ peers k f s C Q (readOutside k idx) A b)
    (j : Fin (outsideBits k)) :
    t (idx j) = s (idx j) :=
  congrFun (peer_facts k f s C Q _ m A b h t ht).1 j

theorem circular_iff_blocks (hl : Hard size) (P : Polynomial ℕ)
    (T : ∀ j, Fin (P.eval j) → BlockTest j) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j),
      (∀ j, Fits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (blockRateAll j (F j) Q (T j))) := by
  rw [circular_iff_below_quota Q hl]
  constructor
  · intro h B F hf
    refine negligible_of_le ?_ (negligible_ofReal_add (relevant_transfer Q hl B F hf)
      (h B F hf))
    intro j
    apply ENNReal.ofReal_le_ofReal
    refine (block_rate_le j (F j) Q (T j)).trans ?_
    rw [abs_sub_comm]
    exact sub_le_iff_le_add.mp (le_abs_self _)
  intro h B F hf
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (relevant_transfer Q hl B F hf)
    (negligible_ofReal_add (h B F hf) (scaled P excluded_small)))
  filter_upwards [Filter.eventually_ge_atTop 31] with j hj
  apply ENNReal.ofReal_le_ofReal
  exact (sub_le_iff_le_add.mp (le_abs_self _)).trans
    (add_le_add le_rfl (block_rate_lower j (F j) Q (T j) hj))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
