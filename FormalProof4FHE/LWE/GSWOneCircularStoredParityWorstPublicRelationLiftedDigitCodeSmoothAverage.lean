import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeSmoothLayout

/-! # Returning to the original secret and randomness of the matrix game -/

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

abbrev Substitute (i : ℕ) :=
  Matrix (Fin (size i)) (Fin (count i)) (ZMod (modulus i)) →
  Matrix (Fin (dimension i)) (Fin (count i)) (ZMod (modulus i)) →
    Body i → Known i → Secret i

noncomputable def average (F : T) :=
  expectation ($ᵗ HType) fun H ↦ expectation Z fun E ↦ expectation noise fun e ↦
    expectation ($ᵗ Known k) fun y ↦ F H E e y

noncomputable def genuine : T := fun H E e y ↦
  if y.2 w.index then
    realRate (assign k w y) (fun _ ↦ y.1) p g H E e else 0

noncomputable def missed (V : Substitute k) : T := fun H E e y ↦
  if y.2 w.index then
    badRate (assign k w y) (fun _ ↦ y.1) (project k w) p g H E e (V H E e y) else 0

theorem load_average :
    kernelLoad k p (anchor k w) g = average k (genuine k w p g) := by
  rw [ParityList.actual_load]
  unfold ParityList.experiment average
  apply congrArg (expectation _)
  funext H
  apply congrArg (expectation _)
  funext E
  apply congrArg (expectation _)
  funext e
  rw [uniform_secret k w]
  apply congrArg (expectation _)
  funext y
  have ht (x : L) (s : S) : reindex k w (y,x,s) (anchor k w) = y.2 w.index := by
    simp [reindex,secretRows,anchor,assign,pivotIndex]
  cases he : y.2 w.index with
  | false => simp only [ht,he,Bool.false_eq_true,ite_false,expectation_const,genuine]
  | true =>
    simp only [ht,he,ite_true,genuine,recoveryRate]
    apply congrArg (expectation _)
    funext x
    rw [swap]
    apply congrArg (expectation _)
    funext C
    apply congrArg (expectation _)
    funext s
    unfold ParityList.correct recovered decodeAt
    simp only [reindex,Equiv.coe_fn_mk,anchor]
    split <;> simp_all only [ite_true,ite_false]

theorem average_mono {F G : T} (h : ∀ H E e y, F H E e y ≤ G H E e y) :
    average k F ≤ average k G :=
  Span.mono_E _ fun _ ↦ Span.mono_E _ fun _ ↦ Span.mono_E _ fun _ ↦ Span.mono_E _ (h _ _ _)

noncomputable def missing (V : Substitute k) := average k (missed k w p g V)

theorem missing_le (V : Substitute k) :
    missing k w p g V ≤ kernelLoad k p (anchor k w) g := by
  rw [load_average]
  apply average_mono
  intro H E e y
  unfold missed genuine
  split
  · exact (loss_bounds k _ _ _ _ _ _ _ _ _ _ _ _).1
  exact le_rfl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
