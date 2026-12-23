import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeSmoothDecision

/-! # Approximating the existential predicate with one Boolean answer -/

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

variable (y : Known k) (x : Prediction.Bits k)
local notation "MatK" => Matrix (Fin (dimension k)) (Fin (size k)) (ZMod (modulus k))
local notation "test" => plantedValue k (reserve k) w.order (pivotIndex k w) (assign k w y x)
local notation "idx" => anchor k w

variable (P : Secret k → Matrix (Fin (dimension k)) (Fin (size k)) (ZMod (modulus k)) → Prop)
variable (d : Matrix (Fin (dimension k)) (Fin (size k)) (ZMod (modulus k)) → Bool)

noncomputable def mistakes :=
  let A := accepts k w y x P
  test (fun C ↦ A C && !d C) y.1 + plain k (fun C ↦ d C && !A C)

theorem reject_bound (hy : y.2 w.index = true) :
    mistakes k w y x P (fun _ ↦ false) ≤ actual k w y x P + (1/2:ℝ)^k := by
  unfold mistakes
  simp only [Bool.not_false,Bool.and_true,Bool.false_and]
  have he : plain k (fun _ ↦ false) = 0 := by
    simp [plain,expectation_const]
  rw [he,add_zero]
  exact accept_le k w y x P hy

theorem charge (hy : y.2 w.index = true) {ε : ℝ} (hd : |test d y.1 - plain k d| ≤ ε) :
    actual k w y x P ≤ mistakes k w y x P d + (ε + (1/2:ℝ)^k) := by
  let A := accepts k w y x P
  have hp : test A y.1 ≤ test (fun C ↦ A C && !d C) y.1 + test d y.1 := by
    unfold plantedValue
    rw [← expectation_add]
    apply Span.mono_E
    intro C
    rw [← expectation_add]
    apply Span.mono_E
    intro s
    dsimp only
    generalize plantRow k _ _ C = B₀
    rcases Bool.eq_false_or_eq_true (A B₀) with h|h <;>
      rcases Bool.eq_false_or_eq_true (d B₀) with h'|h' <;> simp [h,h']
  have hu : plain k d ≤ plain k (fun C ↦ d C && !A C) + plain k A := by
    unfold plain
    rw [← expectation_add]
    apply Span.mono_E
    intro C
    cases h : d C <;> cases h' : A C <;> simp [h,h']
  refine (actual_le k w y x P hy).trans (hp.trans ?_)
  have ha : plain k A ≤ (1/2:ℝ)^k := sparse_accepts k w y x P hy
  have hb := (abs_le.mp hd).2
  change _ ≤ test (fun C ↦ A C && !d C) y.1 + plain k (fun C ↦ d C && !A C) + _
  linarith only [ha,hb,hu]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
