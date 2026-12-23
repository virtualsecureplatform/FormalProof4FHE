import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePanelPin

/-! # Equivalence to a matrix observation of a uniform binary kernel vector -/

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

open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem single_equivalent (hl : Hard size) (P : Polynomial ℕ) (F : ∀ j, Guess j)
    (plan : ∀ j, Plan j) (hf : ∀ j, Fits j (F j) (P.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) ↔
    negligible (fun j ↦ ENNReal.ofReal (singleMean j (shiftPanel j (plan j) (F j)).val)) := by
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

theorem pin_decay (hl : Hard size) (P : Polynomial ℕ) (F : ∀ j, Guess j)
    (plan : ∀ j, Plan j) (l : ∀ j, Fin (dimension j))
    (hf : ∀ j, Fits j (F j) (P.eval j)) (hp : ∀ j, Pinned j (l j) (F j))
    (h : negligible (fun j ↦ ENNReal.ofReal (matrixKernel j (plan j) (F j) (l j)))) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) := by
  choose z hz using fun j ↦ matrix_smallest j (plan j) (l j) (F j)
  let G := fun j ↦ moved j (l j) (F j) (z j)
  have he (j) : wins j (F j) = wins j (G j) := by
    rw [← native_linear j F,← native_linear j G]
    exact (move_rate j _ _ (hp j) (z j)).symm
  simp_rw [he]
  apply (single_equivalent hl (queryPoly P) G plan (fun j ↦ move_fits j _ _ _ P (hf j))).mpr
  refine negligible_of_le ?_ (negligible_ofReal_add (scaled 4 h) (scaled 4 inverse_small))
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [pin_single j _ (l j) _ (move_ok j _ _ (hp j) (z j))]
  simp only [Polynomial.eval_ofNat,Nat.cast_ofNat]
  have hh := hz j
  rw [shifted_kernel_eq] at hh
  exact (unique_comparison j (l j) _).2.trans
    (add_le_add (mul_le_mul_of_nonneg_left hh (by norm_num)) (le_of_eq (by ring)))

theorem circular_iff_matrix_kernel (hl : Hard size) (plan : ∀ j, Plan j) :
    Circular ↔ ∀ (P : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (P.eval j)) →
      ∀ l : ∀ j, Fin (dimension j),
        negligible (fun j ↦ ENNReal.ofReal (matrixKernel j (plan j) (F j) (l j))) := by
  rw [circular_iff_shifted_kernel hl plan]
  constructor
  · intro h P F hf l
    choose z hz using fun j ↦ matrix_largest j (plan j) (l j) (F j)
    exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (hz j))
      (h (queryPoly P) (fun j ↦ moved j (l j) (F j) (z j))
        (fun j ↦ move_fits j _ _ _ P (hf j)) l)
  intro h P F hf l
  let G := fun j ↦ pinned j (l j) (F j)
  have hg : ∀ j, Fits j (G j) (P.eval j) := fun j ↦ pin_fits j _ _ _ (hf j)
  have hh := pin_decay hl P G plan l hg (fun j ↦ pin_ok j _ _) (h P G hg l)
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (pin_dominates j _ _ _))
    ((single_equivalent hl P G plan hg).mp hh)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
