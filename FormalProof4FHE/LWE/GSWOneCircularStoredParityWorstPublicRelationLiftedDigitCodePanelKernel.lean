import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePanelShift

/-! # A uniform joint kernel with witness dependence only in the masks -/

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

noncomputable def shiftedKernel (p : Plan k) (f : Guess k) (j : Fin N) :=
  expectation matrices fun C ↦ expectation matrices fun B ↦
    if h : ∃! t, jointKernel k j C B t then
      let t := Classical.choose h
      expectation targets fun u ↦ expectation ($ᵗ HType) fun H ↦
        expectation Z fun E ↦ expectation err fun e ↦
          if f (shiftedInput k p H E e (restoreRow k u j C) u t) = t then (1:ℝ) else 0
    else 0

theorem shifted_kernel_eq (p : Plan k) (f : Guess k) (j : Fin N) :
    shiftedKernel k p f j = uniqueMean k j (shiftPanel k p f) := by
  unfold shiftedKernel uniqueMean
  apply congrArg (expectation matrices)
  funext C
  apply congrArg (expectation matrices)
  funext B
  split
  next h =>
    have ht : jointKernel k j C B (Classical.choose h) := (Classical.choose_spec h).1
    simp only [rowPanel,shiftPanel,shiftedScore,restoreRow,image_adjust,ht.1,ht.2.1,ite_true,
      zero_add]
    rfl
  rfl

theorem shifted_kernel_iff (hl : Hard size) (P : Polynomial ℕ) (F : ∀ j, Guess j)
    (plan : ∀ j, Plan j) (hf : ∀ j, Fits j (F j) (P.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) ↔
    ∀ l : ∀ j, Fin (dimension j),
      negligible (fun j ↦ ENNReal.ofReal (shiftedKernel j (plan j) (F j) (l j))) := by
  simp_rw [shifted_kernel_eq]
  rw [← unique_decay (fun j ↦ shiftPanel j (plan j) (F j))]
  have ht := shift_transfer hl P F plan hf
  constructor
  · intro h
    refine negligible_of_le ?_ (negligible_ofReal_add ht h)
    intro j
    apply ENNReal.ofReal_le_ofReal
    rw [abs_sub_comm]
    exact sub_le_iff_le_add.mp (le_abs_self _)
  intro h
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal
    (sub_le_iff_le_add.mp (le_abs_self _))) (negligible_ofReal_add ht h)

theorem circular_iff_shifted_kernel (hl : Hard size) (plan : ∀ j, Plan j) :
    Circular ↔ ∀ (P : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (P.eval j)) →
      ∀ l : ∀ j, Fin (dimension j),
        negligible (fun j ↦ ENNReal.ofReal (shiftedKernel j (plan j) (F j) (l j))) := by
  rw [circular_iff_oneWay (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension
    (r := size) Tangent.Clique.Direct.Reorder.Block.fits hl)]
  exact ⟨fun h P F hf ↦ (shifted_kernel_iff hl P F plan hf).mp (h P F hf),
    fun h P F hf ↦ (shifted_kernel_iff hl P F plan hf).mpr (h P F hf)⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
