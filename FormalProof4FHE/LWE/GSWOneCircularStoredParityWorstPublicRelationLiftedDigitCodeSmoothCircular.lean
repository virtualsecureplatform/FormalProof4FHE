import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeSmoothAverage

/-! # Fresh circular security and failure of block recovery under substitution -/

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

theorem average_offset (F : T) (d : ℝ) :
    average k (fun H E e y ↦ F H E e y + d) = average k F + d := by
  simp only [average,expectation_add,expectation_const]

theorem gap_secure (hl : Hard shorter) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ (i : ℕ) (w : Layout i) (p : Plan i) (g : MatrixReader i) (V : Substitute i),
        Reads i g (P.eval i) →
        kernelLoad i p (anchor i w) g ≤ missing i w p g V + ε i := by
  obtain ⟨ε,hε,h⟩ := residual hl reserve (fun _ ↦ le_rfl)
    (fun i ↦ by have := reserve_room i; omega) P
  refine ⟨fun i ↦ max (ε i) 0,?_,?_⟩
  · refine negligible_of_le ?_ hε
    intro i
    rw [ENNReal.ofReal_max,ENNReal.ofReal_zero]
    exact max_le le_rfl bot_le
  intro i w p g V hg
  rw [load_average,missing,← average_offset]
  apply average_mono
  intro H E e y
  unfold genuine missed
  split
  next hy =>
    refine (h i _ w.order (pivotIndex i w) (assign i w y) (fun _ ↦ y.1) (project i w)
      p g H E e (V H E e y) ?_ hg).trans (add_le_add le_rfl (le_max_left _ _))
    intro x
    simp [assign,pivotIndex,hy]
  simp

theorem circular_iff_missing (hl : Hard shorter) (plan : ∀ i, Plan i) :
    Circular ↔ ∀ (P : Polynomial ℕ) (G : ∀ i, MatrixReader i),
      (∀ i, Reads i (G i) (P.eval i)) → ∀ l : ∀ i, Fin (dimension i),
      ∃ (w : ∀ i, Layout i) (V : ∀ i, Substitute i), (∀ i, anchor i (w i) = l i) ∧
        negligible (fun i ↦ ENNReal.ofReal (missing i (w i) (plan i) (G i) (V i))) := by
  have hs : Hard size := Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Suffix.raise
    (fun i ↦ Nat.sub_le _ _) Tangent.Clique.Direct.Reorder.Block.fits hl
  rw [circular_iff_kernel_load hs plan]
  constructor
  · intro h P G hg l
    choose w hw using fun i ↦ choose_layout i (l i)
    refine ⟨w,fun _ _ _ _ _ _ ↦ false,hw,?_⟩
    exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal
      (missing_le i (w i) (plan i) (G i) _)) (h P G hg (fun i ↦ anchor i (w i)))
  intro h P G hg l
  obtain ⟨w,V,hw,hn⟩ := h P G hg l
  obtain ⟨ε,hε,he⟩ := gap_secure hl P
  refine negligible_of_le ?_ (negligible_ofReal_add hn hε)
  intro i
  rw [← hw i]
  exact ENNReal.ofReal_le_ofReal (he i (w i) (plan i) (G i) (V i) (hg i))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
