import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePanelMove

/-! # A single matrix with a sparse affine shift by the kernel vector -/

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

local notation "pads" => ($ᵗ Body k)

def matrixInput (p : Plan k) (j : Fin N) (C : CType) (t : Secret k)
    (H : HType) (E : AType) (e : Body k) : AType :=
  C * H + E + delta k p t - rowTape k j e

def disguise (j : Fin N) (X : AType) (r : Body k) :=
  save (X + rowTape k j r,r)

noncomputable def matrixKernel (p : Plan k) (f : Guess k) (j : Fin N) :=
  expectation matrices fun C ↦ expectation matrices fun B ↦
    if h : ∃! t, jointKernel k j C B t then
      let t := Classical.choose h
      expectation ($ᵗ HType) fun H ↦ expectation Z fun E ↦ expectation err fun e ↦
        expectation pads fun r ↦
          if f (disguise k j (matrixInput k p j C t H E e) r) = t then (1:ℝ) else 0
    else 0

theorem rowTape_add (j : Fin N) (a b : Body k) :
    rowTape k j (a + b) = rowTape k j a + rowTape k j b := by
  ext i l
  by_cases h : i = j <;> simp [rowTape,h]

theorem disguise_eq (p : Plan k) (j : Fin N) (C : CType) (t : Secret k)
    (H : HType) (E : AType) (e z : Body k) (u : Y) (f : Guess k) :
    moved k j f z (shiftedInput k p H E e (restoreRow k u j C) u t) =
      f (disguise k j (matrixInput k p j C t H E e) (u ᵥ* H + e + z)) := by
  simp only [moved,Correction.shifted,shiftedInput,disguise,matrixInput,unpack,
    readView_storeTranscript,Prod.mk_add_mk,rowTape_mul,rowTape_add]
  congr 3
  abel

theorem matrix_kernel_law (p : Plan k) (f : Guess k) (j : Fin N) :
    (expectation pads fun z ↦ shiftedKernel k p (moved k j f z) j) = matrixKernel k p f j := by
  unfold shiftedKernel matrixKernel
  rw [swap pads matrices]
  apply congrArg (expectation matrices)
  funext C
  rw [swap pads matrices]
  apply congrArg (expectation matrices)
  funext B
  by_cases h : ∃! t, jointKernel k j C B t
  · simp only [dite_eq_left h,disguise_eq]
    rw [swap pads targets]
    refine Eq.trans ?_ (expectation_const targets _)
    apply congrArg (expectation targets)
    funext u
    rw [swap pads ($ᵗ HType)]
    apply congrArg (expectation _)
    funext H
    rw [swap pads Z]
    apply congrArg (expectation Z)
    funext E
    rw [swap pads err]
    apply congrArg (expectation err)
    funext e
    exact mean_perm (Equiv.addLeft (u ᵥ* H + e)) _ _ fun z ↦ rfl
  simp only [dite_eq_right h,expectation_const]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
