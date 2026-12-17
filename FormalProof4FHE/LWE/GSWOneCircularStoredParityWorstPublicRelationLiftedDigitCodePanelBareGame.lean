import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePanelBare

/-! # A single noisy matrix suffices for the uniform kernel game -/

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

noncomputable def bareRate (p : Plan k) (g : MatrixReader k) (j : Fin N) :=
  expectation matrices fun C ↦ expectation matrices fun B ↦
    if h : ∃! t, jointKernel k j C B t then
      let t := Classical.choose h
      expectation ($ᵗ HType) fun H ↦ expectation Z fun E ↦ expectation err fun e ↦
        if g (matrixInput k p j C t H E e) = t then (1:ℝ) else 0
    else 0

theorem bare_eq (p : Plan k) (g : MatrixReader k) (j : Fin N) :
    bareRate k p g j = matrixKernel k p (fun v ↦ g (recoverMask k j v)) j := by
  simp only [matrixKernel,bareRate,cancel_pad,expectation_const]

theorem pad_average (p : Plan k) (f : Guess k) (j : Fin N) :
    (expectation pads fun r ↦ bareRate k p (fun X ↦ f (disguise k j X r)) j) =
      matrixKernel k p f j := by
  unfold bareRate matrixKernel
  rw [swap pads matrices]
  apply congrArg (expectation matrices)
  funext C
  rw [swap pads matrices]
  apply congrArg (expectation matrices)
  funext B
  by_cases h : ∃! t, jointKernel k j C B t
  · simp only [dite_eq_left h]
    rw [swap pads ($ᵗ HType)]
    apply congrArg (expectation _)
    funext H
    rw [swap pads Z]
    apply congrArg (expectation Z)
    funext E
    rw [swap pads err]
  simp only [dite_eq_right h,expectation_const]

theorem best_pad (p : Plan k) (f : Guess k) (j : Fin N) :
    ∃ r, matrixKernel k p f j ≤ bareRate k p (fun X ↦ f (disguise k j X r)) j := by
  obtain ⟨r,_,hr⟩ := Finset.exists_max_image Finset.univ
    (fun r ↦ bareRate k p (fun X ↦ f (disguise k j X r)) j) Finset.univ_nonempty
  refine ⟨r,?_⟩
  rw [← pad_average]
  conv_rhs => rw [← expectation_const pads (bareRate k p (fun X ↦ f (disguise k j X r)) j)]
  exact Span.mono_E _ fun a ↦ hr a (Finset.mem_univ _)

theorem circular_iff_bare (hl : Hard size) (plan : ∀ j, Plan j) :
    Circular ↔ ∀ (P : Polynomial ℕ) (G : ∀ j, MatrixReader j), (∀ j, Reads j (G j) (P.eval j)) →
      ∀ l : ∀ j, Fin (dimension j),
        negligible (fun j ↦ ENNReal.ofReal (bareRate j (plan j) (G j) (l j))) := by
  rw [circular_iff_matrix_kernel hl plan]
  constructor
  · intro h P G hg l
    simp_rw [bare_eq]
    exact h (Affine.Digits.Homogeneous.Gates.budget P)
      (fun j v ↦ G j (recoverMask j (l j) v)) (fun j ↦ reads_fits j _ _ P (hg j)) l
  intro h P F hf l
  choose r hr using fun j ↦ best_pad j (plan j) (F j) (l j)
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (hr j))
    (h (queryPoly P) (fun j X ↦ F j (disguise j (l j) X (r j)))
      (fun j ↦ fits_reads j _ _ _ _ (hf j)) l)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
