import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeTransfer
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveAdaptiveMenu

/-! # The full linear part depends only on the modular instance and the coins -/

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

def imageOf (C : CType) (s : Secret k) := binaryEmbed s ᵥ* C

def common (H : HType) (E : AType) (e : Body k) (p : Key) : Batch k :=
  (p.1 * H + E - L,p.2 ᵥ* H + e)

def observe (H : HType) (E : AType) (e : Body k) (p : Key) (s : Secret k) :=
  variant k (common k H E e p) s

def predict (f : Guess k) (H : HType) (E : AType) (e : Body k) (s : Secret k) : Finder k :=
  decodeAt k allCols f id (fun _ ↦ L) (residual k) H E e 0 s

theorem predict_eq (f : Guess k) (H : HType) (E : AType) (e : Body k)
    (s : Secret k) (C : CType) :
    predict k f H E e s C = f (save (observe k H E e (C,imageOf k C s) s)) := by
  unfold predict decodeAt feed fill
  congr 2
  apply Prod.ext
  · ext i j
    simp [Disclosure.Selective.mix,observe,variant,common]
  funext j
  simp [joinBody,observe,variant,common,imageOf,add_assoc]

noncomputable def average (J : HType → AType → Body k → ℝ) :=
  expectation ($ᵗ HType) fun H ↦ expectation Z fun E ↦ expectation err (J H E)

theorem average_bound {J K : HType → AType → Body k → ℝ} {b : ℝ}
    (h : ∀ H E e, |J H E e - K H E e| ≤ b) :
    |average k J - average k K| ≤ b := by
  have hm (H E e) := abs_le.mp (h H E e)
  have ht := Span.mono_E ($ᵗ HType) fun H ↦ Span.mono_E Z fun E ↦ Span.mono_E err
    fun e ↦ sub_le_iff_le_add.mp (hm H E e).2
  have hu := Span.mono_E ($ᵗ HType) fun H ↦ Span.mono_E Z fun E ↦ Span.mono_E err
    fun e ↦ sub_le_iff_le_add.mp (show K H E e - J H E e ≤ b by linarith [(hm H E e).1])
  simp only [expectation_add,expectation_const] at ht hu
  unfold average
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr ht,sub_le_iff_le_add.mpr hu⟩

theorem correct_eq (f : Guess k) :
    modularRate k (aligned k f) =
      average k (fun H E e ↦ correctRate k (predict k f H E e)) := by
  have he (A B : AType) : Disclosure.Selective.mix k allCols A B = A := by
    ext; simp [Disclosure.Selective.mix]
  have hb (a b : Body k) : joinBody k allCols a b = a := by ext; simp [joinBody]
  simp only [modularRate,indexedGame,he,hb,Affine.Lossy.check,PartialSearch.event,
    probOutput_pure,apply_ite ENNReal.toReal,ENNReal.toReal_one,ENNReal.toReal_zero,
    true_eq_decide_iff,strip_save,expectation_const,aligned_save,average,correctRate,predict_eq]
  apply congrArg (expectation _)
  funext H
  rw [swap ($ᵗ CType) Z]
  apply congrArg (expectation _)
  funext E
  simp_rw [swap secrets err]
  rw [swap ($ᵗ CType) err]
  rfl

noncomputable def planted (f : Guess k) :=
  average k (fun H E e ↦ verifyRate k (predict k f H E e))

theorem verification (f : Guess k) (B : Polynomial ℕ) (hf : Fits k f (B.eval k)) :
    |modularRate k (aligned k f) - planted k f| ≤ peak k ((feedPoly+B).eval k) := by
  rw [correct_eq]
  apply average_bound
  intro H E e
  have hc := check_bounds k (predict k f H E e) (fun s ↦
    decode_gates k allCols f id (fun _ ↦ L) (residual k) H E e 0 s B hf)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hc.1)]
  exact sub_le_iff_le_add'.mpr hc.2

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
