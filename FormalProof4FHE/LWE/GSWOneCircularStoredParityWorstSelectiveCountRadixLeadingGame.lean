import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixLeading

/-! # Recovery groups with matching high bits -/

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

open IntervalCover.Circuit.Gates.Elimination
open Correction.Affine.Rigidity.Public.Rows (Coords)
open LeftoverHash
variable (T : Columns k → Secret k) (P : Polynomial ℕ)
variable (U : Columns k → Secret k)


def highSize (j : ℕ) := 2^(dimension j - (scale j ^ 3 + scale j ^ 4))

theorem high_room (hk : 31 ≤ k) : room k (scale k ^ 3) (highSize k) := by
  have hn : 2 * scale k ^ 4 ≤ N := by
    rw [dimension_exact]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by unfold scale; omega) (by decide))
  have hd : scale k ^ 3 ≤ scale k ^ 4 :=
    Nat.pow_le_pow_right (by unfold scale; omega) (by decide)
  have hq : quota k ≤ 2^(scale k ^ 4) :=
    (Nat.le_mul_of_pos_right _ (by unfold scale; positivity)).trans
      ((quota_saving k (by omega)).trans (Nat.pow_le_pow_right (by decide) (charge_bound k hk)))
  unfold room highSize
  refine (Nat.mul_le_mul_left _ hq).trans ?_
  rw [← pow_add,← pow_add,
    show scale k ^ 3 + (N - (scale k ^ 3 + scale k ^ 4)) + scale k ^ 4 = N by omega]

theorem high_pair (hk : 11 ≤ k) (he : E ∈ support Z)
    (h : shared k f s C Q (highBits k Y₀ W) m Y₀ b)
    (t u : Secret k) (ht : t ∈ peers k f s C Q (highBits k Y₀ W) Y₀ b)
    (hu : u ∈ peers k f s C Q (highBits k Y₀ W) Y₀ b)
    (hne : t ≠ u) : nearHit k u Y₀ W t := by
  obtain ⟨htag,hc,_⟩ := peer_facts k f s C Q _ m Y₀ b h t ht
  obtain ⟨hutag,huc,_⟩ := peer_facts k f s C Q _ m Y₀ b h u hu
  exact high_near k u Y₀ W t hne (pair_short k u C H E hk he t (hc.trans huc.symm))
    (highBits_eq k u Y₀ W (by omega) t (htag.trans hutag.symm))

noncomputable def leadingRate :=
  expectation ($ᵗ Columns k) fun U ↦
    expectation ($ᵗ HType) fun X ↦ expectation (seeds k) fun Y ↦
      expectation Z fun T ↦ expectation err fun e ↦
        let a := embedRows k Y * X + T
        sharedFraction k f Y Q (highBits k a U) (highSize k) a
          (fun u ↦ liftRecord k u ᵥ* X + e)

theorem leading_le :
    leadingRate k f Q ≤ packedRate k (relevant k f Q) := by
  rw [leadingRate,← expectation_const ($ᵗ Columns k) (packedRate k (relevant k f Q))]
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
  exact shared_le k f Y Q (highBits k (embedRows k Y * H + E) U) (highSize k) (embedRows k Y * H + E) (fun u ↦ liftRecord k u ᵥ* H + e)

theorem packed_le_leading (hk : 31 ≤ k) :
    packedRate k (relevant k f Q) ≤ leadingRate k f Q + excluded k := by
  rw [leadingRate,← expectation_const ($ᵗ Columns k) (packedRate k (relevant k f Q)),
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
  exact tagged_tape_bound k f Y Q (highBits k (embedRows k Y * H + E) U) (highSize k) (embedRows k Y * H + E)
    (fun u ↦ liftRecord k u ᵥ* H + e) (by omega) (high_room k hk)

theorem circular_iff_leading (hl : Hard size) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j),
      (∀ j, Fits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (leadingRate j (F j) Q)) := by
  rw [circular_iff_below_quota Q hl]
  constructor
  · intro h B F hf
    refine negligible_of_le ?_ (negligible_ofReal_add (relevant_transfer Q hl B F hf)
      (h B F hf))
    intro j
    apply ENNReal.ofReal_le_ofReal
    refine (leading_le j (F j) Q).trans ?_
    rw [abs_sub_comm]
    exact sub_le_iff_le_add.mp (le_abs_self _)
  intro h B F hf
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (relevant_transfer Q hl B F hf)
    (negligible_ofReal_add (h B F hf) excluded_small))
  filter_upwards [Filter.eventually_ge_atTop 31] with j hj
  apply ENNReal.ofReal_le_ofReal
  exact (sub_le_iff_le_add.mp (le_abs_self _)).trans
    (add_le_add le_rfl (packed_le_leading j (F j) Q hj))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
