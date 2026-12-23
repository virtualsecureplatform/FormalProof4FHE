import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeSmoothCircular

/-! # Transferring fresh row randomness to the anchor -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
open GSWSelfKey Prediction BoundedMoment GSWSampling Security
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open TFHE.NoiseBounds LatticeCrypto

open Triangle.FreeMask.Extract (size)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "D" => size k - 1
local notation "Y" => Fin (D) → R
local notation "K" => (Fintype.card (Y) : ℝ)
local notation "M" => (2^k : ℕ)
local notation "B" => dimension k * narrowPrecision k

open LeftoverHash
open Correction.Affine.Rigidity.Public (swap)
variable (n : ℕ)
local notation "S" => Prediction.Bits n
local notation "W" => width k
local notation "AType" => Matrix (Fin (D)) (Fin (n+1)) R
local notation "V" => Fin (n+1) → R
local notation "X" => (AType) × (V)
local notation "Coins" => Fin n → Fin (M) × Fin (M)
local notation "Raw" => Fin n → Y
local notation "Out" => (Y) × R
local notation "lwe" => binary (D) (n+1) (RecursiveQuadraticParameters.narrow k)

open Disclosure.Selective (avg_close)
local notation "realX" => LearningWithErrors.distr lwe
local notation "randX" => LearningWithErrors.uniformDistr lwe
local notation "chi" => RecursiveQuadraticParameters.narrow k
local notation "err" => ProbComp.sampleIID (n+1) chi
local notation "src" => batch (modulus k) (D) (n+1) W
local notation "costL" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost shorter k

open Disclosure.Selective (codeWires)
open Correction.Affine (Secret)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
local notation "J" => Fin (size k)
local notation "CType" => Matrix (Fin N) J R
local notation "Z" => BatchTranscript R (D) (n+2)
local notation "wires" => batch (modulus k) (D) (n+2) W
variable {m : ℕ}
local notation "Ext" => Matrix (Fin m) J R
variable (π : Fin (dimension k) ≃ Fin (n+1) ⊕ Fin m)

local notation "RowV" => Fin (size k) → R
local notation "mats" => ($ᵗ CType)
local notation "pads" => ($ᵗ (RowV))

variable (i j : Fin (dimension k)) (t : Secret k) (F : Matrix (Fin (dimension k))
  (Fin (size k)) (ZMod (modulus k)) → ℝ)

theorem translate_input (z : RowV) :
    (expectation mats fun C ↦ F (restoreRow k z i C)) = expectation mats F :=
  mean_perm (Equiv.subRight (adjust k (blank k) i z)) _ _ (fun _ ↦ rfl)

theorem transfer_pad (z : RowV) (C : CType) :
    restoreRow k z i (plantRow k j t C) =
      restoreRow k (if t i then z else 0) j (plantRow k j t (restoreRow k z i C)) := by
  have he : imageOf k (restoreRow k z i C) t =
      if t i then imageOf k C t + z else imageOf k C t := image_adjust k t i C z
  unfold plantRow
  rw [he,restore_add]
  have hz : (if t i then z else 0) +
      -(if t i then imageOf k C t + z else imageOf k C t) = -imageOf k C t := by
    split <;> abel
  rw [hz]
  unfold restoreRow
  exact sub_right_comm _ _ _

theorem pad_law :
    (expectation pads fun z ↦ expectation mats fun C ↦ F (restoreRow k z i (plantRow k j t C))) =
      if t i then expectation mats F else expectation mats fun C ↦ F (plantRow k j t C) := by
  have e (z : RowV) :
      (expectation mats fun C ↦ F (restoreRow k z i (plantRow k j t C))) =
      expectation mats fun C ↦ F (restoreRow k (if t i then z else 0) j (plantRow k j t C)) := by
    simp_rw [transfer_pad k i j t]
    exact translate_input k i (fun C ↦ F (restoreRow k (if t i then z else 0) j
      (plantRow k j t C))) z
  simp_rw [e]
  cases h : t i with
  | false =>
    have hz (C : CType) : restoreRow k 0 j C = C := by
      ext a l
      simp [restoreRow,adjust]
    simp only [Bool.false_eq_true,ite_false,hz,expectation_const]
  | true =>
    simp only [ite_true]
    rw [swap]
    have hr (C : CType) :
        (expectation pads fun z ↦ F (restoreRow k z j (plantRow k j t C))) =
        expectation pads fun z ↦ F (restoreRow k z j C) := by
      simp only [plantRow,restore_add]
      exact mean_perm (Equiv.addRight (-imageOf k C t)) _ _ (fun _ ↦ rfl)
    simp_rw [hr]
    rw [swap]
    simp only [translate_input,expectation_const]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
