import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePackedSupport

/-! # A bound when few supported secrets decode on each mask restriction -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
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

open Disclosure.Selective
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine.Lossy (noise)
open LeftoverHash
local notation "D" => size k
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "Y" => Fin D → R
local notation "Key" => CType × (Fin D → R)
local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "L" => Prod.fst (Correction.Affine.genuine k)
attribute [local instance] response_dim



local notation "Q" => (Fintype.card (Y) : ℝ)
local notation "matrices" => ($ᵗ CType)
local notation "Label" => Fin (capacity k)


local notation "SpaceV" => EuclideanSpace ℝ (Secret k)
local notation "Dcard" => (Fintype.card (Secret k) : ℝ)

open Correction.Affine.Digits
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Distinct (Seeds)
open Sampler.Gates (Generator)
open Sampler.Counting (refRate)
open Filter
open scoped Topology

variable (I : Positions k) (f : Guess k)

def fewCorrect : Prop := ∀ x : Batch k, (correctOn k I f x).card ≤ 2^k

theorem supported_count (hk : 31 ≤ k) (h : fewCorrect k I f)
    (H : HType) (C : Seed k) (E : AType) (e : Body k) :
    (expectation secrets fun s ↦ if succeedsOn k I f H C E e s then (1:ℝ) else 0) ≤
      (1/2:ℝ)^k := by
  refine le_trans ?_ (cell_rare k C (retainBits k I H C E e) (succeedsOn k I f H C E e)
    (2^k) (label_budget k hk))
  apply Span.mono_E
  intro s
  have hc := (Finset.card_le_card (correct_subset k I f H C E e s)).trans (h _)
  simp only [hc,and_true,le_refl]

theorem face_step (H : HType) (C : Seed k) (E : AType) (e : Body k) (s : Secret k) :
    maskResponse k (orient k I) f s (countView k H C E e (counts k C s)) =
      f (save (faceDraw k I H C E e s)) := by
  simp only [maskResponse,Feedback.step,Feedback.query,unpack,countView,
    readView_storeTranscript,faceDraw,translatedBatch,maskDraw]

theorem pay_support (a b c : Prop) [Decidable a] [Decidable b] [Decidable c]
    (hc : c ↔ a ∧ b) :
    (if b then (1:ℝ) else 0) ≤ (if c then 1 else 0) + (if a then 0 else 1) := by
  by_cases ha : a <;> by_cases hb : b <;> simp [hc,ha,hb]

set_option maxHeartbeats 800000 in
theorem face_bound (hk : 31 ≤ k) (h : fewCorrect k I f) :
    packedRate k (maskResponse k (orient k I) f) ≤ (1/2:ℝ)^k + noise k := by
  rw [packed_mean,baseMean]
  conv_rhs => rw [← expectation_const ($ᵗ HType) ((1/2:ℝ)^k + noise k)]
  apply Span.mono_E
  intro H
  conv_rhs => rw [← expectation_const (seeds k) ((1/2:ℝ)^k + noise k)]
  apply Span.mono_E
  intro C
  conv_rhs => rw [← expectation_const Z ((1/2:ℝ)^k + noise k)]
  apply support_mono
  intro E he
  let J := fun e s ↦ if succeedsOn k I f H C E e s then (1:ℝ) else 0
  let K := fun e s ↦ if faceDraw k I H C E e s ∈ support (freshKey s) then (0:ℝ) else 1
  have hj : (expectation err fun e ↦ expectation secrets (J e)) ≤ (1/2:ℝ)^k := by
    conv_rhs => rw [← expectation_const err ((1/2:ℝ)^k)]
    exact Span.mono_E _ fun e ↦ supported_count k I f hk h H C E e
  have hu : (expectation err fun e ↦ expectation secrets (K e)) ≤ noise k := by
    unfold K
    rw [swap err]
    conv_rhs => rw [← expectation_const secrets (noise k)]
    exact Span.mono_E _ fun s ↦ face_outside k I H C E he s
  refine le_trans ?_ (add_le_add hj hu)
  rw [← expectation_add]
  apply Span.mono_E
  intro e
  rw [← expectation_add]
  apply Span.mono_E
  intro s
  rw [face_step]
  exact pay_support (faceDraw k I H C E e s ∈ support (freshKey s))
    (f (save (faceDraw k I H C E e s)) = s) (succeedsOn k I f H C E e s) Iff.rfl

theorem fresh_of_few_correct (hl : Hard size) (P : Polynomial ℕ)
    (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (P.eval j))
    (I' : ∀ j, Positions j) (h : ∀ᶠ j in atTop, fewCorrect j (I' j) (F j)) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (mask_transfer hl P F (fun j ↦ orient j (I' j)) hf)
    (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible Affine.Lossy.negligible_noise))
  filter_upwards [h,eventually_ge_atTop 31] with j hj hk
  exact ENNReal.ofReal_le_ofReal ((sub_le_iff_le_add.mp (le_abs_self _)).trans
    (add_le_add le_rfl (face_bound j _ _ hk hj)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
