import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitMarginal

/-! # Bounds for one view and for two openings computed from that view -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open PublicRelation.ErrorBits (parity parity_val)
open Correction.Affine (Secret Body)
open Correction.Affine.Digits (active shift payoff rate endpoint)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

open Disclosure.Selective.Counts
open Triangle.FreeMask.Extract (size)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
open Correction.Affine (cross)
open Correction.Affine.Rigidity.Public (swap)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "HType" => Matrix (Fin (size k)) (Fin M) R
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)
local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "secrets" => ($ᵗ Secret k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)

open Correction.Affine.Lossy (noise flood negligible_noise)
local notation "slope" => Prod.fst (Correction.Affine.genuine k)

open Correction.Affine.Rigidity.Public
open Correction.Affine.Rigidity.Public.Rows.Projection (raw)
open IntervalCover.Circuit.Gates.Validation
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (BatchSize)
attribute [local instance] response_dim

noncomputable def oneView (J : Secret k → Batch k → ℝ) :=
  expectation ($ᵗ HType) fun H ↦ expectation (seeds k) fun C ↦
    expectation Z fun E ↦ expectation err fun e ↦
      expectation secrets fun s ↦ J s (drawBatch k H C E s e)

theorem one_add (J K : Secret k → Batch k → ℝ) :
    oneView k (fun s X ↦ J s X + K s X) = oneView k J + oneView k K := by
  simp only [oneView,expectation_add]

theorem one_mono {J K : Secret k → Batch k → ℝ} (h : ∀ s X, J s X ≤ K s X) :
    oneView k J ≤ oneView k K := by
  apply Span.mono_E
  intro H
  apply Span.mono_E
  intro C
  apply Span.mono_E
  intro E
  apply Span.mono_E
  intro e
  exact Span.mono_E _ fun s ↦ h s _

noncomputable def miss (s : Secret k) (X : Batch k) : ℝ :=
  if X ∈ support (freshKey s) then 0 else 1

theorem miss_bound : oneView k (miss k) ≤ loss k := by
  rw [← expectation_const ($ᵗ HType) (loss k)]
  apply Span.mono_E
  intro H
  rw [← expectation_const (seeds k) (loss k)]
  apply Span.mono_E
  intro C
  rw [← expectation_const Z (loss k)]
  apply support_mono
  intro E he
  rw [swap err secrets,← expectation_const secrets (loss k)]
  exact Span.mono_E _ (unsupported k H C E he)

noncomputable def detected (F : Response k) (s : Secret k) (X : Batch k) : ℝ :=
  if conflict k s (F s) (save X) then 1 else 0

theorem detected_eq (F : Response k) : conflictRate k F = oneView k (detected k F) := rfl

theorem detects (F : Response k) (s : Secret k) (X : Batch k)
    (hx : X ∈ support (freshKey s)) (ht : opens k (F s) X) (hne : s ≠ F s (save X)) :
    detected k F s X = 1 := by
  have hh : conflict k s (F s) (save X) := by
    simp only [conflict,tests,raw,readView_storeTranscript]
    exact ⟨public_valid k s X hx,ht,hne⟩
  exact ite_eq_left hh

noncomputable def localCollision (F G : Response k) :=
  oneView k fun s X ↦ if diverge k (F s) (G s) X X then 1 else 0

set_option maxHeartbeats 1000000 in
theorem local_bound (F G : Response k) :
    localCollision k F G ≤ conflictRate k F + conflictRate k G + loss k := by
  refine le_trans ?_ (add_le_add le_rfl (miss_bound k))
  rw [detected_eq,detected_eq,← one_add,← one_add]
  apply one_mono
  intro s X
  have hn (L : Response k) : 0 ≤ detected k L s X := by unfold detected; split <;> norm_num
  have hm : 0 ≤ miss k s X := by unfold miss; split <;> norm_num
  split
  next h =>
    by_cases hx : X ∈ support (freshKey s)
    · by_cases hs : s = F s (save X)
      · rw [detects k G s X hx h.2.1 (fun he ↦ h.2.2 (hs.symm.trans he))]
        exact (le_add_of_nonneg_left (hn F)).trans (le_add_of_nonneg_right hm)
      rw [detects k F s X hx h.1 hs]
      exact (le_add_of_nonneg_right (hn G)).trans (le_add_of_nonneg_right hm)
    rw [miss,ite_eq_right hx]
    exact le_add_of_nonneg_left (add_nonneg (hn F) (hn G))
  exact add_nonneg (add_nonneg (hn F) (hn G)) hm

theorem local_secure (hl : Hard size) (B D : Polynomial ℕ) (F G : ∀ j, Response j)
    (hf : ∀ j s, Fits j (F j s) (B.eval j)) (hg : ∀ j s, Fits j (G j s) (D.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (localCollision j (F j) (G j))) :=
  negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (local_bound j _ _))
    (negligible_ofReal_add (negligible_ofReal_add (binding hl B F hf) (binding hl D G hg))
      loss_negligible)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
