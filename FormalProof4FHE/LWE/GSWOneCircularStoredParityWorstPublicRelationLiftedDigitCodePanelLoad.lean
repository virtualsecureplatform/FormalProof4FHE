import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePanelAdvice

/-! # Counting correct kernel vectors on a single independent uniform matrix -/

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

def unpadReader (j : Fin N) (g : MatrixReader k) : Guess k :=
  fun v ↦ g (recoverMask k j v)

noncomputable def trialValue (p : Plan k) (j : Fin N) (g : MatrixReader k)
    (C : CType) (t : Secret k) :=
  expectation ($ᵗ HType) fun H ↦ expectation Z fun E ↦ expectation err fun e ↦
    if g (matrixInput k p j C t H E e) = t then (1:ℝ) else 0

theorem unpad_input (p : Plan k) (j : Fin N) (C : CType) (t : Secret k)
    (H : HType) (E : AType) (e : Body k) (u : Y) :
    recoverMask k j (shiftedInput k p H E e (restoreRow k u j C) u t) =
      matrixInput k p j C t H E e := by
  simp only [recoverMask,shiftedInput,matrixInput,unpack,readView_storeTranscript,
    rowTape_mul,rowTape_add]
  abel

theorem trial_row (p : Plan k) (j : Fin N) (g : MatrixReader k)
    (C : CType) (t : Secret k) (ht : t j = true) (hc : imageOf k C t = 0) :
    (rowPanel k j (shiftPanel k p (unpadReader k j g))).val C t =
      trialValue k p j g C t := by
  change (expectation targets fun u ↦
    shiftedScore k p (unpadReader k j g) (restoreRow k u j C) t) = _
  have he (u : Y) : imageOf k (restoreRow k u j C) t = u := by
    rw [restoreRow,image_adjust,ite_eq_left ht,hc,zero_add]
  simp only [shiftedScore,he,unpadReader,unpad_input,expectation_const,trialValue]

noncomputable def kernelLoad (p : Plan k) (j : Fin N) (g : MatrixReader k) :=
  expectation matrices fun C ↦ (1/Q) * ∑ t ∈ side k j true,
    if imageOf k C t = 0 then trialValue k p j g C t else 0

theorem load_eq (p : Plan k) (j : Fin N) (g : MatrixReader k) :
    kernelLoad k p j g = anchoredMean k j (shiftPanel k p (unpadReader k j g)) := by
  rw [← anchored_law k j _ 0]
  apply congrArg (expectation matrices)
  funext C
  apply congrArg (fun z : ℝ ↦ 1/Q * z)
  apply Finset.sum_congr rfl
  intro t ht
  unfold panel_weight hit
  by_cases hc : imageOf k C t = 0
  · rw [ite_eq_left hc,ite_eq_left hc,one_mul,trial_row k _ _ _ _ _ (Finset.mem_filter.mp ht).2 hc]
  rw [ite_eq_right hc,ite_eq_right hc,zero_mul]

theorem kernel_load_bounds (p : Plan k) (j : Fin N) (g : MatrixReader k) :
    bareRate k p g j ≤ kernelLoad k p j g ∧
    kernelLoad k p j g ≤ 4 * bareRate k p g j + 4/Q := by
  rw [bare_eq,← matrix_kernel_law]
  have he (z : Body k) : shiftedKernel k p (moved k j (unpadReader k j g) z) j =
      shiftedKernel k p (unpadReader k j g) j := by
    have hh (v : View k) :
        moved k j (unpadReader k j g) z v = unpadReader k j g v := by
      simp only [moved,unpadReader,Correction.shifted,recoverMask,Prod.add_def,
        unpack,readView_storeTranscript,rowTape_add]
      congr 1
      abel
    rw [funext hh]
  change (expectation ($ᵗ Body k) fun z ↦ shiftedKernel k p (moved k j (unpadReader k j g) z) j)
    ≤ _ ∧ _ ≤ 4 * (expectation ($ᵗ Body k) fun z ↦
      shiftedKernel k p (moved k j (unpadReader k j g) z) j) + _
  simp_rw [he,expectation_const,shifted_kernel_eq,load_eq]
  exact unique_comparison _ _ _

open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem circular_iff_kernel_load (hl : Hard size) (plan : ∀ j, Plan j) :
    Circular ↔ ∀ (P : Polynomial ℕ) (G : ∀ j, MatrixReader j), (∀ j, Reads j (G j) (P.eval j)) →
      ∀ l : ∀ j, Fin (dimension j),
        negligible (fun j ↦ ENNReal.ofReal (kernelLoad j (plan j) (l j) (G j))) := by
  rw [circular_iff_bare hl plan]
  constructor
  · intro h P G hg l
    refine negligible_of_le ?_ (negligible_ofReal_add (scaled 4 (h P G hg l)) (scaled 4 inverse_small))
    intro j
    simp only [Polynomial.eval_ofNat,Nat.cast_ofNat]
    exact ENNReal.ofReal_le_ofReal ((kernel_load_bounds j _ _ _).2.trans_eq (by ring))
  exact fun h P G hg l ↦ negligible_of_le
    (fun j ↦ ENNReal.ofReal_le_ofReal (kernel_load_bounds j _ _ _).1) (h P G hg l)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
