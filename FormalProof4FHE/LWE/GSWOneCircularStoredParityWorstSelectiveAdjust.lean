import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveGates

/-! # Moving a secret-dependent affine term into the selected masks -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "MP" => matrixMaskProblem N D M (narrow k)
local notation "Z" => matrixErrorSampler N M (narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)


open GSWMixedStoredView
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
open Correction.Affine.Lossy.Gates

local instance adjust_dim_ne (j : ℕ) : NeZero (dimension j) :=
  ⟨by have := dimension_ge j; omega⟩

variable (P : Secret k → Table k)

def adjust (s : Secret k) : Guess k :=
  shifted k f (-(P s),-(binaryEmbed s ᵥ* P s))

theorem adjust_save (s : Secret k) (A : AType) (b : Body k) :
    adjust k f P s (save (A,b)) =
      f (save (A - P s,b - binaryEmbed s ᵥ* P s)) := by
  simp only [adjust,shifted,unpack,readView_storeTranscript,Prod.mk_add_mk,sub_eq_add_neg]

theorem adjust_random :
    evalDist (LearningWithErrors.randomExperiment MP (indexedDriver k I (adjust k f P))) =
    evalDist (LearningWithErrors.randomExperiment MP (Correction.Affine.Lossy.driver k f)) := by
  simp only [LearningWithErrors.randomExperiment,matrixMaskProblem,LearningWithErrors.uniformDistr,
    indexedDriver,Correction.Affine.Lossy.driver,bind_assoc,pure_bind]
  refine evalDist_bind_congr' _ fun H ↦ ?_
  refine Eq.trans (mix_uniform k I (fun A ↦ do
    let s ← $ᵗ Secret k
    Correction.Affine.Lossy.check k (adjust k f P s) s A (binaryEmbed s ᵥ* A))) ?_
  rw [evalDist_bind_bind_swap,evalDist_bind_bind_swap ($ᵗ AType) ($ᵗ Secret k)
    (fun A s ↦ Correction.Affine.Lossy.check k f s A (binaryEmbed s ᵥ* A))]
  refine evalDist_bind_congr' _ fun s ↦ ?_
  rw [← evalDist_bind_bijective_uniform_cross _ (AddGroup.addRight_bijective (P s))
    (fun A ↦ Correction.Affine.Lossy.check k (adjust k f P s) s A (binaryEmbed s ᵥ* A))]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  unfold Correction.Affine.Lossy.check
  refine evalDist_bind_congr' _ fun e ↦ ?_
  rw [adjust_save,add_sub_cancel_right,vecMul_add]
  have he : binaryEmbed s ᵥ* A + binaryEmbed s ᵥ* P s + e +
      signal (native k) (publicSamples k) s - binaryEmbed s ᵥ* P s =
      binaryEmbed s ᵥ* A + e + signal (native k) (publicSamples k) s := by abel
  rw [he]

noncomputable def adjustedRate :=
  Pr[= true | indexedGame k I (adjust k f P)].toReal

theorem adjust_finite (F : ∀ j, Guess j) :
    |wins k (F k) - adjustedRate k I (F k) P| ≤ N *
      LearningWithErrors.realAdvantage (binary D M (narrow k))
        (indexedTest k I (adjust k (F k) P)) + noise k := by
  have h := (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    (indexed_remove k I (adjust k (F k) P))
  have hm : LearningWithErrors.realAdvantage MP (indexedDriver k I (adjust k (F k) P)) =
      N * LearningWithErrors.realAdvantage (binary D M (narrow k))
        (indexedTest k I (adjust k (F k) P)) := by
    rw [matrixMask_advantage_eq_card_mul_randomRowLWE,binary_cost]
    rfl
  rw [← hm,advantage_eq_boolDistAdvantage,ProbComp.boolDistAdvantage,
    probOutput_congr rfl (adjust_random k I (F k) P),Correction.Affine.Lossy.random k F,
    abs_sub_comm _ (wins k (F k))]
  exact (abs_sub_le _ _ _).trans (add_le_add le_rfl h)

theorem adjust_transfer (hl : Hard size) (B : Polynomial ℕ) (J : ∀ j, Fin (count j) → Bool)
    (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (B.eval j))
    (L : ∀ j, Secret j → Table j) :
    negligible (fun j ↦ ENNReal.ofReal (|wins j (F j) - adjustedRate j (J j) (F j) (L j)|)) := by
  have hg (j : ℕ) (s : Secret j) :
      Fits j (adjust j (F j) (L j) s) ((queryPoly B).eval j) := by
    intro i
    rw [query_eval]
    exact (translate (native j) (publicSamples j) (show modulus j = 2^width j by
      unfold modulus; rfl) (fun x ↦ F j x i) (hf j i)
      (-(L j s),-(binaryEmbed s ᵥ* L j s))).budget (Nat.le_succ _)
  have hh := discharge hl (queryPoly B)
    (fun j ↦ indexedTest j (J j) (adjust j (F j) (L j)))
    (fun j ↦ indexed_mixture j _ _ (hg j))
  have hu := Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle.scaled
    Affine.Lossy.poly hh
  refine negligible_of_le ?_ (negligible_ofReal_add hu Affine.Lossy.negligible_noise)
  intro j
  rw [Affine.Lossy.poly_eval]
  exact ENNReal.ofReal_le_ofReal (adjust_finite j (J j) (L j) F)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
