import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePackedLocal

/-! # Restricting disagreement to internal quadratic mask entries -/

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

abbrev Positions (j : ℕ) := Fin (dimension j - freeBits j) → Fin (dimension j)
variable (I : Positions k)

def retainBits : Labeler k (Seen k) := fun _ _ _ _ s ↦ s ∘ I

noncomputable def orient : Plan k := fun l ↦
  match shape (native k) N pub l with
  | .quadratic i _ => decide (i ∉ Set.range I)
  | _ => false

def internalEntry (a : Fin N) (l : Fin M) : Prop :=
  match shape (native k) N pub l with
  | .quadratic i j => i ∉ Set.range I ∧ j ∉ Set.range I ∧ a = i
  | _ => False

theorem entry_constant (s y : Secret k) (hs : s ∘ I = y ∘ I)
    (a : Fin N) (l : Fin M) (h : ¬internalEntry k I a l) :
    Feedback.delta k (orient k I) s a l = Feedback.delta k (orient k I) y a l := by
  have eq (i : Fin N) (hi : i ∈ Set.range I) : s i = y i := by
    obtain ⟨u,rfl⟩ := hi
    exact congrFun hs u
  unfold internalEntry at h
  simp only [Feedback.delta,Matrix.of_apply,orient]
  cases he : shape (native k) N pub l with
  | zero => rfl
  | linear i => rfl
  | quadratic i j =>
    rw [he] at h
    by_cases hi : i ∈ Set.range I
    · simp [Feedback.column,hi,eq i hi]
    by_cases hj : j ∈ Set.range I
    · simp [Feedback.column,hi,eq j hj]
    have ha : a ≠ i := fun e ↦ h ⟨hi,hj,e⟩
    simp [Feedback.column,hi,Pi.single_eq_of_ne ha]

noncomputable def localAnswers (f : Guess k) (x : Batch k) :=
  Finset.univ.filter fun y : Secret k ↦ ∃ A : AType,
    (∀ a l, ¬internalEntry k I a l → A a l = x.1 a l) ∧ f (save (A,x.2)) = y

noncomputable def translatedBatch (x : Batch k) (s : Secret k) : Batch k :=
  (x.1 + Feedback.delta k (orient k I) s,x.2)

theorem local_mem (f : Guess k) (x : Batch k) (s y : Secret k)
    (hs : s ∘ I = y ∘ I) (hy : Feedback.step k (orient k I) f (save x) y = y) :
    y ∈ localAnswers k I f (translatedBatch k I x s) := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.1 + Feedback.delta k (orient k I) y,?_,?_⟩
  · intro a l hl
    simp only [translatedBatch,Matrix.add_apply,entry_constant k I s y hs a l hl]
  simpa only [translatedBatch,Feedback.step,Feedback.query,unpack,readView_storeTranscript] using hy

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
