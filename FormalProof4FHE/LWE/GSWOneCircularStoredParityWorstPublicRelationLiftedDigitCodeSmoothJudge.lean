import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeSmoothRisk

/-! # Fresh GSW and approximate decision of successful completion -/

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

open Disclosure.Selective
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback (Plan)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
local notation "CType" => Matrix (Fin N) (Fin (size k)) R
local notation "HType" => Matrix (Fin (size k)) (Fin (count k)) R
local notation "A0" => Matrix (Fin N) (Fin (count k)) R
local notation "L" => Prediction.Bits k
local notation "S" => Prediction.Bits (reserve k)
local notation "Z" => matrixErrorSampler N (count k) (RecursiveQuadraticParameters.narrow k)
local notation "noise" => ProbComp.sampleIID (count k) (fresh k)

variable (w : Layout k) (p : Plan k) (g : MatrixReader k)
local notation "T" => HType → A0 → Body k → Known k → ℝ
local notation "realRate" => recoveryRate k (reserve k) w.order (pivotIndex k w)
local notation "badRate" => lostRate k (reserve k) w.order (pivotIndex k w)

local notation "mats" => ($ᵗ CType)
local notation "Q" => (Fintype.card (Fin (size k) → R) : ℝ)
local notation "hidden" => ($ᵗ S)
local notation "labels" => ($ᵗ L)

theorem circular_iff_judge (hl : Hard shorter) (plan : ∀ i, Plan i) :
    Circular ↔ ∀ (P : Polynomial ℕ) (G : ∀ i, MatrixReader i),
      (∀ i, Reads i (G i) (P.eval i)) → ∀ l : ∀ i, Fin (dimension i),
      ∃ (w : ∀ i, Layout i) (budget : Polynomial ℕ) (f : ∀ i, Judge i),
        (∀ i, anchor i (w i) = l i) ∧ (∀ i, budgeted i (f i) (budget.eval i)) ∧
        negligible (fun i ↦ ENNReal.ofReal (risk i (w i) (plan i) (G i) (f i))) := by
  have hs : Hard size := Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Suffix.raise
    (fun i ↦ Nat.sub_le _ _) Tangent.Clique.Direct.Reorder.Block.fits hl
  rw [circular_iff_kernel_load hs plan]
  constructor
  · intro h P G hg l
    choose w hw using fun i ↦ choose_layout i (l i)
    refine ⟨w,0,decline,hw,?_,?_⟩
    · intro i H E e y x
      rw [Polynomial.eval_zero]
      exact Builds.constant _ false
    exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal
      (decline_bound i (w i) (plan i) (G i))) (negligible_ofReal_add
        (h P G hg (fun i ↦ anchor i (w i))) DiscreteGaussianTail.half_pow_negligible)
  intro h P G hg l
  obtain ⟨w,budget,f,hw,hf,hn⟩ := h P G hg l
  obtain ⟨ε,hε,he⟩ := risk_bound hl budget
  refine negligible_of_le ?_ (negligible_ofReal_add hn hε)
  intro i
  rw [← hw i]
  exact ENNReal.ofReal_le_ofReal (he i (w i) (plan i) (G i) (f i) (hf i))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
