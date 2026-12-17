import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveHashPrediction

/-! # Binary coefficient rows for selective compression -/

open OracleComp Matrix FormalProof4FHE.LWE
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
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


open Correction.Affine.Lossy.Gates
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic


local notation "U" => Fin D → Bool
local notation "V" => Fin M → R
local notation "bs" => Fin N → Fin D → Bool
local notation "err" => ProbComp.sampleIID M (narrow k)
variable (F : Secret k → Guess k)

def embedRows (C : bs) : CType := Matrix.of fun i ↦ binaryEmbed (C i)

def realRow (H : HType) : ProbComp V := do
  let u ← $ᵗ U
  let e ← err
  return binaryEmbed u ᵥ* H + e

def sampler (p : ℕ) (H : HType) (j : Fin N) : ProbComp V :=
  if j.val < p then $ᵗ V else realRow k H

def masks (p : ℕ) (H : HType) := sampleRowMatrix N M (sampler k p H)

def hybrid (p : ℕ) := do
  let H ← $ᵗ HType
  let A ← masks k p H
  indexedDriver k I F (H,A)

def insert (i : Fin N) (H : HType) (y : V) :=
  sampleRowMatrix N M fun j ↦ if j = i then pure y else sampler k i.val H j

def test (i : Fin N) (x : ShortBatch k) := do
  let A ← insert k i x.1 x.2
  indexedDriver k I F (x.1,A)

theorem insert_law (i : Fin N) (H : HType) (p : ℕ) (hp : p = i.val ∨ p = i.val+1) :
    evalDist (sampler k p H i >>= insert k i H) = evalDist (masks k p H) := by
  have he : insert k i H = fun y ↦ sampleRowMatrix N M fun j ↦
      if j = i then pure y else sampler k p H j := by
    funext y
    apply congrArg (sampleRowMatrix N M)
    funext j
    by_cases h : j = i
    · simp [h]
    have hj : j.val ≠ i.val := fun e ↦ h (Fin.ext e)
    have hh : j.val < p ↔ j.val < i.val := by omega
    simp [sampler,hh]
  rw [he]
  have ht := evalDist_map_eq_of_evalDist_eq
    (FormalProof4FHE.FiniteProduct.evalDist_pull_coordinate N (sampler k p H) i) Matrix.of
  simpa [masks,sampleRowMatrix,map_bind] using ht

theorem real_step (i : Fin N) :
    evalDist (LearningWithErrors.realExperiment (binary D M (narrow k)) (test k I F i)) =
      evalDist (hybrid k I F i.val) := by
  simp only [LearningWithErrors.realExperiment,LearningWithErrors.distr,binary,embeddedBatchProblem,
    test,hybrid,bind_assoc,pure_bind]
  refine evalDist_bind_congr' _ fun H ↦ ?_
  have h := insert_law k i H i.val (Or.inl rfl)
  have he : sampler k i.val H i = realRow k H := by simp [sampler]
  rw [he] at h
  have ht := evalDist_bind (realRow k H >>= insert k i H) (fun A ↦ indexedDriver k I F (H,A))
  rw [h,← evalDist_bind] at ht
  simpa only [realRow,bind_assoc,pure_bind] using ht

theorem random_step (i : Fin N) :
    evalDist (LearningWithErrors.randomExperiment (binary D M (narrow k)) (test k I F i)) =
      evalDist (hybrid k I F (i.val+1)) := by
  simp only [LearningWithErrors.randomExperiment,LearningWithErrors.uniformDistr,binary,
    embeddedBatchProblem,test,hybrid,bind_assoc,pure_bind]
  refine evalDist_bind_congr' _ fun H ↦ ?_
  have h := insert_law k i H (i.val+1) (Or.inr rfl)
  have he : sampler k (i.val+1) H i = $ᵗ V := by simp [sampler]
  rw [he] at h
  have ht := evalDist_bind (($ᵗ V) >>= insert k i H) (fun A ↦ indexedDriver k I F (H,A))
  rw [h,← evalDist_bind] at ht
  simpa only [bind_assoc] using ht


def seeds := Fin.mOfFn N fun _ ↦ $ᵗ U

theorem all_real (H : HType) :
    evalDist (do
      let C ← seeds k
      let E ← Z
      return embedRows k C * H + E) = evalDist (masks k 0 H) := by
  let pair : ProbComp ((Fin D → Bool) × (Fin M → R)) := do
    let u ← $ᵗ U
    let e ← err
    return (u,e)
  let act (p : (Fin D → Bool) × (Fin M → R)) := binaryEmbed p.1 ᵥ* H + p.2
  let finish (p : Fin N → (Fin D → Bool) × (Fin M → R)) := Matrix.of fun j ↦ act (p j)
  have hz := FormalProof4FHE.FiniteProduct.evalDist_fin_mOfFn_zip N (fun _ ↦ $ᵗ U) (fun _ ↦ err)
  have ht := evalDist_map_eq_of_evalDist_eq hz finish
  have hm : finish <$> Fin.mOfFn N (fun _ ↦ pair) = masks k 0 H := by
    have he : act <$> pair = realRow k H := by simp [act,pair,realRow,monad_norm]
    have hh := FormalProof4FHE.FiniteProduct.map_fin_mOfFn_const N pair act
    have hs : sampler k 0 H = fun _ ↦ realRow k H := by funext j; simp [sampler]
    unfold masks sampleRowMatrix
    rw [hs,← he,← hh,Functor.map_map]
  rw [← hm]
  refine Eq.trans ?_ ht
  simp only [seeds,matrixErrorSampler,ProbComp.sampleIID,map_eq_bind_pure_comp,bind_assoc,
    pure_bind,Function.comp_apply]
  rfl

theorem all_uniform (H : HType) : evalDist (masks k N H) = evalDist ($ᵗ AType) := by
  have hs : sampler k N H = fun _ ↦ $ᵗ V := by funext j; exact ite_eq_left j.isLt
  rw [masks,hs]
  exact evalDist_sampleRowMatrix_uniform N M

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
