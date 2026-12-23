import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitRemoval
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveAdjust

/-! # Compression with a uniform modular matrix and high quadratic digits -/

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

open Triangle.FreeMask.Extract (binary_cost)
open FormalProof4FHE.BlockBinary
open Correction.Affine.Lossy.Gates
local notation "MP" => matrixMaskProblem N D M (RecursiveQuadraticParameters.narrow k)

noncomputable def modularRate (G : Response k) :=
  Pr[= true | indexedGame k allCols (stripSignal k G)].toReal

theorem modular_finite (G : Response k) :
    |linearRate k G - modularRate k G| ≤ N *
      LearningWithErrors.realAdvantage (binary D M (RecursiveQuadraticParameters.narrow k))
        (indexedTest k allCols (stripSignal k G)) + noise k := by
  have h := (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    (indexed_remove k allCols (stripSignal k G))
  have hm : LearningWithErrors.realAdvantage MP (indexedDriver k allCols (stripSignal k G)) =
      N * LearningWithErrors.realAdvantage (binary D M (RecursiveQuadraticParameters.narrow k))
        (indexedTest k allCols (stripSignal k G)) := by
    rw [matrixMask_advantage_eq_card_mul_randomRowLWE,binary_cost]
    rfl
  rw [← hm,advantage_eq_boolDistAdvantage,ProbComp.boolDistAdvantage,
    linear_random,abs_sub_comm _ (linearRate k G)]
  exact (abs_sub_le _ _ _).trans (add_le_add le_rfl h)

theorem modular_transfer (hl : Hard size) (B : Polynomial ℕ) (F : ∀ j, Response j)
    (hf : ∀ j s, Fits j (F j s) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal |linearRate j (F j) - modularRate j (F j)|) := by
  have hg (j : ℕ) (s : Secret j) :
      Fits j (stripSignal j (F j) s) ((queryPoly B).eval j) := by
    intro i
    rw [query_eval]
    exact (translate (native j) (publicSamples j) (show modulus j = 2^width j by
      unfold modulus; rfl) (fun x ↦ F j s x i) (hf j s i)
      (0,-StoredParity.signal (native j) (publicSamples j) s)).budget (Nat.le_succ _)
  have hh := discharge hl (queryPoly B)
    (fun j ↦ indexedTest j (fun _ ↦ true) (stripSignal j (F j)))
    (fun j ↦ indexed_mixture j _ _ (hg j))
  have hu := Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle.scaled
    Affine.Lossy.poly hh
  refine negligible_of_le ?_ (negligible_ofReal_add hu Affine.Lossy.negligible_noise)
  intro j
  rw [Affine.Lossy.poly_eval]
  exact ENNReal.ofReal_le_ofReal (modular_finite j _)

theorem recover_transfer (hl : Hard size) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal |wins j (F j) - modularRate j (aligned j (F j))|) := by
  have ht := modular_transfer hl (queryPoly B) (fun j ↦ aligned j (F j))
    (fun j ↦ aligned_small j _ B (hf j))
  refine negligible_of_le ?_ (negligible_ofReal_add native_overhead_negligible ht)
  intro j
  exact ENNReal.ofReal_le_ofReal ((abs_sub_le _ (linearRate j (aligned j (F j))) _).trans
    (add_le_add (align_bound j F) le_rfl))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
