import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePackedFace

/-! # Supported fresh inputs with identical bodies -/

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

open Correction.Affine.Lossy (noise)
open FormalProof4FHE.BlockBinary
variable (I : Positions k)

def maskDraw (H : HType) (C : Seed k) (E : AType) (e : Body k) (s : Secret k) : Batch k :=
  (embedRows k C * H + E,liftRecord k (counts k C s) ᵥ* H + e)

noncomputable def faceDraw (H : HType) (C : Seed k) (E : AType) (e : Body k) (s : Secret k) :=
  translatedBatch k I (maskDraw k H C E e s) s

theorem face_outside (H : HType) (C : Seed k) (E : AType) (he : E ∈ support Z) (s : Secret k) :
    (expectation err fun e ↦ if faceDraw k I H C E e s ∈ support (freshKey s)
      then (0:ℝ) else 1) ≤ noise k := by
  let A := embedRows k C * H + E + Feedback.delta k (orient k I) s
  let b := liftRecord k (counts k C s) ᵥ* H
  have hb := DigitResponse.move k s A b (binaryEmbed s ᵥ* E) _
    (Correction.Affine.Lossy.small k s E he)
  have hc : b + binaryEmbed s ᵥ* E = binaryEmbed s ᵥ* A + sig s := by
    unfold A b
    rw [vecMul_add,vecMul_add,← vecMul_vecMul,counts_eq,Feedback.identity]
    abel
  rw [hc] at hb
  have hz : (expectation err fun e ↦ DigitResponse.outside k s A
      (binaryEmbed s ᵥ* A + sig s + e)) ≤ 0 := by
    rw [← expectation_const err (0:ℝ)]
    apply support_mono
    intro e hm
    simp only [DigitResponse.outside,ite_eq_left (on_support k s A e hm),le_refl]
  exact hb.trans ((add_le_add le_rfl hz).trans_eq (add_zero _))

noncomputable def correctOn (f : Guess k) (x : Batch k) :=
  Finset.univ.filter fun y : Secret k ↦ ∃ A : AType,
    (∀ a l, ¬internalEntry k I a l → A a l = x.1 a l) ∧
      (A,x.2) ∈ support (freshKey y) ∧ f (save (A,x.2)) = y

def succeedsOn (f : Guess k) (H : HType) (C : Seed k) (E : AType) (e : Body k)
    (s : Secret k) : Prop :=
  faceDraw k I H C E e s ∈ support (freshKey s) ∧ f (save (faceDraw k I H C E e s)) = s

theorem sameCell_spec {α : Type} (C : Seed k) (ℓ : Secret k → α) (ok : Secret k → Prop)
    (s y : Secret k) (h : y ∈ sameCell k C ℓ ok s) :
    counts k C y = counts k C s ∧ ℓ y = ℓ s ∧ ok y :=
  (Finset.mem_filter.mp h).2

theorem correct_subset (f : Guess k) (H : HType) (C : Seed k) (E : AType) (e : Body k)
    (s : Secret k) :
    sameCell k C (retainBits k I H C E e) (succeedsOn k I f H C E e) s ⊆
      correctOn k I f (faceDraw k I H C E e s) := by
  intro y hy
  obtain ⟨he,hi,hv,hw⟩ := sameCell_spec k _ _ _ _ _ hy
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,(faceDraw k I H C E e y).1,?_,?_⟩
  · intro a l hl
    simp only [faceDraw,translatedBatch,maskDraw,Matrix.add_apply,entry_constant k I y s hi a l hl]
  · have hb : (faceDraw k I H C E e s).2 = (faceDraw k I H C E e y).2 := by
      simp only [faceDraw,translatedBatch,maskDraw,he]
    rw [hb]
    exact ⟨hv,hw⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
