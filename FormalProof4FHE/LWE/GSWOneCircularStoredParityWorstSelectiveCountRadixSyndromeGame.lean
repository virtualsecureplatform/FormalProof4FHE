import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixSyndrome

/-! # External and projected SIS witnesses from the same recoveries -/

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

open Correction.Affine.Rigidity.Public.Rows (witness index)
open Correction.Affine.Rigidity.Public.Rows.Projection
open TFHE.NoiseBounds
variable (H : Matrix (Fin (size k)) (Fin (count k)) (ZMod (modulus k))) (E : Table k)
local notation "Y₀" => (embedRows k C * H + E)

variable (J : HSeed k) (y : Body k)


variable (W : Columns k)

theorem common_solutions (hk : 11 ≤ k) (he : E ∈ support Z)
    (h : shared k f s C Q (syndromeTag k Y₀ W) m Y₀ b) :
    ∃ V : Finset (Solution k), m ≤ V.card + 1 ∧
      ∀ v ∈ V, Solves k W v ∧ Solves k (matrix k J (save (Y₀,y))) v ∧
        ∃ t ∈ peers k f s C Q (syndromeTag k Y₀ W) Y₀ b, v = pairVector k s Y₀ t := by
  obtain ⟨V,hV,hp⟩ := many_solutions k f s C Q _ m b H E J y hk he h
  refine ⟨V,hV,fun v hv ↦ ?_⟩
  obtain ⟨hs,t,ht,rfl⟩ := hp v hv
  refine ⟨syndrome_solves k f s C Q m b H E W hk he h t ht ?_,hs,t,ht,rfl⟩
  rintro rfl
  exact hs.1 (by rw [pairVector,sub_self])

noncomputable def syndromeRate :=
  expectation ($ᵗ Columns k) fun U ↦
    expectation ($ᵗ HType) fun X ↦ expectation (seeds k) fun Y ↦
      expectation Z fun T ↦ expectation err fun e ↦
        let a := embedRows k Y * X + T
        sharedFraction k f Y Q (syndromeTag k a U) (syndromeSize k) a
          (fun u ↦ liftRecord k u ᵥ* X + e)

theorem syndrome_le :
    syndromeRate k f Q ≤ packedRate k (relevant k f Q) := by
  rw [syndromeRate,← expectation_const ($ᵗ Columns k) (packedRate k (relevant k f Q))]
  apply Span.mono_E
  intro U
  rw [packed_form]
  apply Span.mono_E
  intro H
  apply Span.mono_E
  intro Y
  apply Span.mono_E
  intro E
  apply Span.mono_E
  intro e
  exact shared_le k f Y Q (syndromeTag k (embedRows k Y * H + E) U) (syndromeSize k) (embedRows k Y * H + E) (fun u ↦ liftRecord k u ᵥ* H + e)


theorem packed_le_syndrome (hk : 31 ≤ k) :
    packedRate k (relevant k f Q) ≤ syndromeRate k f Q + excluded k := by
  rw [syndromeRate,← expectation_const ($ᵗ Columns k) (packedRate k (relevant k f Q)),
    ← expectation_const ($ᵗ Columns k) (excluded k),← expectation_add]
  apply Span.mono_E
  intro U
  rw [packed_form,← expectation_const ($ᵗ HType) (excluded k),← expectation_add]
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
  exact tagged_tape_bound k f Y Q (syndromeTag k (embedRows k Y * H + E) U) (syndromeSize k) (embedRows k Y * H + E)
    (fun u ↦ liftRecord k u ᵥ* H + e) (by omega) (syndrome_room k hk)



theorem circular_iff_syndrome (hl : Hard size) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j),
      (∀ j, Fits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (syndromeRate j (F j) Q)) := by
  rw [circular_iff_below_quota Q hl]
  constructor
  · intro h B F hf
    refine negligible_of_le ?_ (negligible_ofReal_add (relevant_transfer Q hl B F hf)
      (h B F hf))
    intro j
    apply ENNReal.ofReal_le_ofReal
    refine (syndrome_le j (F j) Q).trans ?_
    rw [abs_sub_comm]
    exact sub_le_iff_le_add.mp (le_abs_self _)
  intro h B F hf
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (relevant_transfer Q hl B F hf)
    (negligible_ofReal_add (h B F hf) excluded_small))
  filter_upwards [Filter.eventually_ge_atTop 31] with j hj
  apply ENNReal.ofReal_le_ofReal
  exact (sub_le_iff_le_add.mp (le_abs_self _)).trans
    (add_le_add le_rfl (packed_le_syndrome j (F j) Q hj))


end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
