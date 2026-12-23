import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeSmoothMistakes

/-! # One-sided decision errors in the original matrix game -/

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

abbrev Judge (i : ℕ) :=
  Matrix (Fin (size i)) (Fin (count i)) (ZMod (modulus i)) →
  Matrix (Fin (dimension i)) (Fin (count i)) (ZMod (modulus i)) →
  Body i → Known i → Prediction.Bits i →
  Matrix (Fin (dimension i)) (Fin (size i)) (ZMod (modulus i)) → Bool

def budgeted (f : Judge k) (a : ℕ) :=
  ∀ H E e y x, Builds (codeWires k) {f H E e y x} a

noncomputable def winner (H : HType) (E : A0) (e : Body k) (t : Secret k) (C : CType) :=
  g (matrixInput k p (anchor k w) C t H E e) = t

noncomputable def penalty (f : Judge k) : T :=
  fun H E e y ↦ if y.2 w.index then expectation labels fun x ↦
    mistakes k w y x (winner k w p g H E e) (f H E e y x) else 0

noncomputable def risk (f : Judge k) := average k (penalty k w p g f)

theorem genuine_value (H : HType) (E : A0) (e : Body k) (y : Known k) :
    genuine k w p g H E e y =
      if y.2 w.index then expectation labels fun x ↦
        actual k w y x (winner k w p g H E e) else 0 := by
  unfold genuine recoveryRate actual
  split
  · apply congrArg (expectation _)
    funext x
    apply congrArg (expectation _)
    funext C
    apply congrArg (expectation _)
    funext s
    simp only [recovered,decodeAt,winner,complete,reindex,Equiv.coe_fn_mk,anchor]
    congr 1
  rfl

def decline : Judge k := fun _ _ _ _ _ _ ↦ false

theorem decline_bound :
    risk k w p g (decline k) ≤ kernelLoad k p (anchor k w) g + (1/2:ℝ)^k := by
  rw [load_average,risk,← average_offset]
  apply average_mono
  intro H E e y
  rw [genuine_value,penalty]
  split
  next hy =>
    rw [← expectation_const labels ((1/2:ℝ)^k),← expectation_add]
    exact Span.mono_E _ fun x ↦ reject_bound k w y x _ hy
  exact le_add_of_nonneg_right (by positivity)

theorem risk_bound (hl : Hard shorter) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ (i : ℕ) (w : Layout i) (p : Plan i) (g : MatrixReader i) (f : Judge i),
        budgeted i f (P.eval i) →
        kernelLoad i p (anchor i w) g ≤ risk i w p g f + ε i := by
  obtain ⟨δ,hδ,h⟩ := uniform_secure hl reserve (fun _ ↦ le_rfl)
    (fun i ↦ by have := reserve_room i; omega) P
  have hm : negligible (fun i ↦ ENNReal.ofReal (max (δ i) 0)) := by
    refine negligible_of_le ?_ hδ
    intro i
    rw [ENNReal.ofReal_max,ENNReal.ofReal_zero]
    exact max_le le_rfl bot_le
  refine ⟨_,negligible_ofReal_add hm DiscreteGaussianTail.half_pow_negligible,?_⟩
  intro i w p g f hf
  rw [load_average,risk,← average_offset]
  apply average_mono
  intro H E e y
  rw [genuine_value,penalty]
  split
  next hy =>
    rw [← expectation_const ($ᵗ Prediction.Bits i) (max (δ i) 0 + (1/2:ℝ)^i),← expectation_add]
    apply Span.mono_E
    intro x
    exact charge i w y x _ _ hy
      ((h i _ w.order (pivotIndex i w) (assign i w y x) y.1 _ (hf H E e y x)).trans
        (le_max_left _ _))
  exact le_add_of_nonneg_right (add_nonneg (le_max_right _ _) (by positivity))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
