import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePanelMatrixGame

/-! # Circuit conversions between a single matrix and a randomized presentation -/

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

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Correction.Affine.Digits.Homogeneous.Gates (input budget)
local notation "readX" => unpack (native k) pub
local notation "S" => Circuit.wires k

def bare (X : AType) := save (X,(0 : Body k))
abbrev MatrixReader := AType → Secret k

def Reads (g : MatrixReader k) (b : ℕ) :=
  ∀ i, Builds (pull (bare k) S) {fun X ↦ g X i} b

def recoverMask (j : Fin N) (v : View k) :=
  (readX v).1 - rowTape k j (readX v).2

theorem cancel_pad (j : Fin N) (X : AType) (r : Body k) :
    recoverMask k j (disguise k j X r) = X := by
  simp only [recoverMask,disguise,unpack,readView_storeTranscript,add_sub_cancel_right]

theorem mask_bundle (j : Fin N) :
    Builds S (pull (recoverMask k j) (pull (bare k) S))
      ((N+1)*M*W*(scaleCost W + adder W)) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  let G := fun v ↦ (recoverMask k j v,(0 : Body k))
  have he : pull (recoverMask k j) (pull (bare k) S) =
      pull G (batch (modulus k) N M W) := by
    unfold Circuit.wires stored pull bare G
    rw [Set.image_image,Set.image_image]
    simp only [Function.comp_def,readView_storeTranscript]
  rw [he]
  apply bundle
  constructor
  · intro l a
    have hh : Has S W (fun v ↦ rowTape k j (readX v).2 l a) 0 := by
      by_cases hl : l = j
      · simp only [rowTape,of_apply,hl,ite_true]
        exact (Affine.Digits.Homogeneous.Gates.input k).body _
      simp only [rowTape,of_apply,hl,ite_false]
      exact constant _
    simp only [G,recoverMask,sub_eq_add_neg]
    exact (plus hq ((Affine.Digits.Homogeneous.Gates.input k).mask l a) (negate hq hh)).budget (by omega)
  · intro a
    exact (constant _).budget (Nat.zero_le _)

theorem reads_fits (j : Fin N) (g : MatrixReader k) (P : Polynomial ℕ)
    (hg : Reads k g (P.eval k)) :
    Fits k (fun v ↦ g (recoverMask k j v)) ((Affine.Digits.Homogeneous.Gates.budget P).eval k) := by
  intro i
  rw [Affine.Digits.Homogeneous.Gates.eval]
  have h := (hg i).subst (recoverMask k j)
  rw [show pull (recoverMask k j) {fun X ↦ g X i} =
    {(fun X ↦ g X i) ∘ recoverMask k j} from Set.image_singleton] at h
  exact Builds.series (mask_bundle k j) h

theorem fits_reads (j : Fin N) (f : Guess k) (r : Body k) (P : Polynomial ℕ)
    (hf : Fits k f (P.eval k)) :
    Reads k (fun X ↦ f (disguise k j X r)) ((queryPoly P).eval k) := by
  intro i
  have h := (move_fits k j f r P hf i).subst (bare k)
  rw [show pull (bare k) {fun v ↦ moved k j f r v i} =
    {(fun v ↦ moved k j f r v i) ∘ bare k} from Set.image_singleton] at h
  simp only [Function.comp_def,bare,moved,Correction.shifted,unpack,readView_storeTranscript,
    Prod.mk_add_mk,zero_add] at h
  exact h

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
