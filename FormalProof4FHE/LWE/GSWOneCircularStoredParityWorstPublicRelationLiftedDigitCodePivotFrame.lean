import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotCopies

/-! # Independent projection directions annihilating any small set of rows -/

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

open Correction.Affine.Rigidity.Public.Rows.Projection
open Correction.Affine.Rigidity.Public.Rows (Coords)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
local notation "TSet" => Finset (Fin N)
local notation "Depth" => Fin (depth k)

structure ReductionFrame (T : TSet) (V : T → Fin D → R) where
  slot : Depth ↪ Fin D
  axis : Depth → Fin D → R
  zero : ∀ l a, V a ⬝ᵥ axis l = 0
  minor : ∀ l m, axis l (slot m) = if m = l then 1 else 0

theorem frame_exists (T : TSet) (ht : T.card + depth k ≤ D)
    (V : T → Fin D → R) : Nonempty (ReductionFrame k T V) := by
  let e := Fintype.equivFin T
  obtain ⟨S,Z',hs,hz,hu⟩ := Disclosure.kernel_basis
    (q := modulus k) (by unfold modulus; exact ⟨_,rfl⟩) (fun i ↦ V (e.symm i))
  have hc : Fintype.card (Depth) ≤ Fintype.card (↥(Sᶜ : Finset (Fin D))) := by
    rw [Fintype.card_fin,Fintype.card_coe,Finset.card_compl,Fintype.card_fin]
    rw [Fintype.card_coe] at hs
    omega
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le hc
  let f : Depth ↪ Fin D := u.trans (Function.Embedding.subtype fun i ↦ i ∈ Sᶜ)
  refine ⟨f,fun l ↦ Z' (f l),?_,?_⟩
  · intro l a
    simpa using hz (f l) (e a)
  intro l m
  rw [hu (f l) (f m) (Finset.mem_compl.mp (u m).property)]
  simp only [f.injective.eq_iff]

noncomputable def frame (T : TSet) (ht : T.card + depth k ≤ D)
    (X : CType) := Classical.choice (frame_exists k T ht (fun a ↦ X a.val))

theorem frame_same (T : TSet) (ht : T.card + depth k ≤ D)
    (X X' : CType) (h : ∀ a ∈ T, X a = X' a) :
    (frame k T ht X).slot = (frame k T ht X').slot ∧
    (frame k T ht X).axis = (frame k T ht X').axis := by
  have he : (fun a : T ↦ X a.val) = (fun a : T ↦ X' a.val) := funext fun a ↦ h _ a.property
  exact ⟨congrArg (fun V ↦ (Classical.choice (frame_exists k T ht V)).slot) he,
    congrArg (fun V ↦ (Classical.choice (frame_exists k T ht V)).axis) he⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
