import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixShortCount

/-! # Secret-indexed circuits on an entire native linear batch -/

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
local notation "MP" => matrixMaskProblem N D M (RecursiveQuadraticParameters.narrow k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)


open Correction.Affine.Lossy.Gates
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic



open GSWMixedStoredView
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
open Correction.Affine.Rigidity.Public (swap)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "secrets" => ($ᵗ Secret k)
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "sig" => signal (native k) (publicSamples k)
local instance response_dim (j : ℕ) : NeZero (dimension j) :=
  ⟨by have := dimension_ge j; omega⟩

abbrev Response (j : ℕ) := Secret j → Guess j
variable (G : Response k)


def stripSignal : Response k := fun s ↦ Correction.shifted k (G s) (0,-sig s)

def putSignal : Response k := fun s ↦ Correction.shifted k f (0,sig s)

theorem strip_save (s : Secret k) (A : AType) (b : Body k) :
    stripSignal k G s (save (A,b + sig s)) = G s (save (A,b)) := by
  simp only [stripSignal,Correction.shifted,unpack,readView_storeTranscript,Prod.mk_add_mk,
    add_zero,add_neg_cancel_right]

theorem put_save (s : Secret k) (A : AType) (b : Body k) :
    putSignal k f s (save (A,b)) = f (save (A,b + sig s)) := by
  simp only [putSignal,Correction.shifted,unpack,readView_storeTranscript,Prod.mk_add_mk,add_zero]

noncomputable def linearRate :=
  expectation ($ᵗ AType) fun A ↦ expectation secrets fun s ↦ expectation err fun e ↦
    if G s (save (A,binaryEmbed s ᵥ* A + e)) = s then (1:ℝ) else 0

theorem native_linear (F : ∀ j, Guess j) :
    linearRate k (putSignal k (F k)) = wins k (F k) := by
  rw [← Affine.Lossy.random k F]
  simp only [LearningWithErrors.randomExperiment,LearningWithErrors.uniformDistr,
    matrixMaskProblem,Affine.Lossy.driver,Affine.Lossy.check,bind_assoc,pure_bind,
    PartialSearch.event,probOutput_pure,apply_ite ENNReal.toReal,ENNReal.toReal_one,
    ENNReal.toReal_zero,true_eq_decide_iff,linearRate,put_save,expectation_const]

theorem linear_random :
    Pr[= true | LearningWithErrors.randomExperiment MP
      (indexedDriver k allCols (stripSignal k G))].toReal = linearRate k G := by
  have he (A B : AType) : mix k allCols A B = A := by ext; simp [mix]
  simp only [LearningWithErrors.randomExperiment,LearningWithErrors.uniformDistr,
    matrixMaskProblem,indexedDriver,he,Affine.Lossy.check,bind_assoc,pure_bind,
    PartialSearch.event,probOutput_pure,apply_ite ENNReal.toReal,ENNReal.toReal_one,
    ENNReal.toReal_zero,true_eq_decide_iff,linearRate,strip_save,expectation_const]

noncomputable def packedRate :=
  Pr[= true | compressed k allCols (stripSignal k G)].toReal

theorem linear_finite :
    ∃ i, |linearRate k G - packedRate k G| ≤
      (N:ℝ)*rowGap k allCols (stripSignal k G) i + noise k := by
  let Y := stripSignal k G
  obtain ⟨i,hi⟩ := largest k allCols Y
  refine ⟨i,?_⟩
  unfold chanceAt at hi
  rw [probOutput_congr rfl (finish k allCols Y),probOutput_congr rfl (start k allCols Y)] at hi
  rw [linear_random] at hi
  exact (abs_sub_le _ _ _).trans (add_le_add hi
    ((abs_probOutput_toReal_sub_le_tvDist _ _).trans (absorb k allCols Y)))

theorem linear_transfer (hl : Hard size) (B : Polynomial ℕ) (F : ∀ j, Response j)
    (hf : ∀ j s, Fits j (F j s) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (|linearRate j (F j) - packedRate j (F j)|)) := by
  have hg (j : ℕ) (s : Secret j) :
      Fits j (stripSignal j (F j) s) ((queryPoly B).eval j) := by
    intro i
    rw [query_eval]
    exact (translate (native j) (publicSamples j) (show modulus j = 2^width j by
      unfold modulus; rfl) (fun x ↦ F j s x i) (hf j s i)
      (0,-signal (native j) (publicSamples j) s)).budget (Nat.le_succ _)
  choose i hi using fun j ↦ linear_finite j (F j)
  have hh := discharge hl (queryPoly B)
    (fun j ↦ test j (fun _ ↦ true) (stripSignal j (F j)) (i j))
    (fun j ↦ cost_bound j _ _ _ (hg j))
  have hu := scaled Affine.Lossy.poly hh
  refine negligible_of_le ?_ (negligible_ofReal_add hu Affine.Lossy.negligible_noise)
  intro j
  rw [Affine.Lossy.poly_eval]
  exact ENNReal.ofReal_le_ofReal (hi j)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
