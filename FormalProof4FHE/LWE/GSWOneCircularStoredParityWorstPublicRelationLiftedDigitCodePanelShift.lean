import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePanelTotal

/-! # Mask translation with a uniform modular code -/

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

open Triangle.FreeMask.Extract.Row (pivot change undo act inverse adjacent)
local notation "targets" => ($ᵗ (Fin D → R))

open Correction.Affine.Digits.Feedback (Plan delta)
open FormalProof4FHE.BlockBinary

def shiftedInput (p : Plan k) (H : HType) (E : AType) (e : Body k)
    (C : CType) (u : Y) (t : Secret k) :=
  save (C * H + E + delta k p t,u ᵥ* H + e)

noncomputable def shiftedScore (p : Plan k) (f : Guess k) (C : CType) (t : Secret k) :=
  expectation ($ᵗ HType) fun H ↦ expectation Z fun E ↦ expectation err fun e ↦
    if f (shiftedInput k p H E e C (imageOf k C t) t) = t then (1:ℝ) else 0

noncomputable def shiftPanel (p : Plan k) (f : Guess k) : BoundedPanel k :=
  ⟨shiftedScore k p f,by
    intro C t
    unfold shiftedScore
    constructor
    · conv_lhs => rw [← expectation_const ($ᵗ HType) (0:ℝ)]
      apply Span.mono_E
      intro H
      conv_lhs => rw [← expectation_const Z (0:ℝ)]
      apply Span.mono_E
      intro E
      conv_lhs => rw [← expectation_const err (0:ℝ)]
      apply Span.mono_E
      intro e
      split <;> norm_num
    · conv_rhs => rw [← expectation_const ($ᵗ HType) (1:ℝ)]
      apply Span.mono_E
      intro H
      conv_rhs => rw [← expectation_const Z (1:ℝ)]
      apply Span.mono_E
      intro E
      conv_rhs => rw [← expectation_const err (1:ℝ)]
      apply Span.mono_E
      intro e
      split <;> norm_num⟩

theorem single_shift (p : Plan k) (f : Guess k) :
    singleMean k (shiftPanel k p f).val = modularRate k (maskResponse k p f) := by
  have he (A B : AType) : Disclosure.Selective.mix k allCols A B = A := by
    ext; simp [Disclosure.Selective.mix]
  have hb (a b : Body k) : joinBody k allCols a b = a := by ext; simp [joinBody]
  simp only [singleMean,shiftPanel,modularRate,indexedGame,he,hb,
    Affine.Lossy.check,PartialSearch.event,probOutput_pure,apply_ite ENNReal.toReal,
    ENNReal.toReal_one,ENNReal.toReal_zero,true_eq_decide_iff,strip_save,expectation_const]
  rw [swap ($ᵗ HType) matrices]
  apply congrArg (expectation matrices)
  funext C
  unfold shiftedScore
  rw [swap secrets ($ᵗ HType)]
  apply congrArg (expectation _)
  funext H
  rw [swap secrets Z]
  simp only [maskResponse,Affine.Digits.Feedback.step,Affine.Digits.Feedback.query,
    unpack,readView_storeTranscript,shiftedInput,imageOf]
  rfl

theorem shift_transfer (hl : Hard size) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (plan : ∀ j, Plan j) (hf : ∀ j, Fits j (F j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal
      |wins j (F j) - singleMean j (shiftPanel j (plan j) (F j)).val|) := by
  simp_rw [single_shift,fun j ↦ (mask_linear j (plan j) F).symm]
  apply modular_transfer hl (queryPoly B)
  intro j s i
  rw [query_eval]
  have h := (Correction.translate (native j) (publicSamples j) (show modulus j = 2^width j by
    unfold modulus; rfl) (fun x ↦ F j x i) (hf j i)
    (delta j (plan j) s,0)).budget (Nat.le_succ _)
  simp only [Prod.add_def,add_zero] at h
  exact h


end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
