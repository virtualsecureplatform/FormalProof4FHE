import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixQuota

/-! # Restricting the lossy experiment to the remaining genuine successes -/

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
attribute [local instance] response_dim

variable (G : Response k)


variable (s : Secret k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners.Combined.Active (ones ceiling concentration)
variable (C : Seed k)


open Tangent.Clique (guessAt)
open Interaction (Groups)
variable (Q : Polynomial ℕ)
local notation "factor" => (((Q.eval k : ℕ) : ℝ) + 1)

noncomputable def relevant : Response k := fun t ↦
  if belowQuota k f t Q then putSignal k f t else fun _ i ↦ !(t i)

theorem flip_miss : (fun i ↦ !(s i)) ≠ s := by
  intro h
  let i : Fin N := ⟨0,by have := dimension_ge k; omega⟩
  have he := congrFun h i
  cases ha : s i <;> simp [ha] at he

theorem relevant_at (x : View k) :
    relevant k f Q s x = s ↔ belowQuota k f s Q ∧ putSignal k f s x = s := by
  unfold relevant
  split
  · next h => simp [h]
  next h => simp [h,flip_miss k s]

theorem relevant_fits (B : Polynomial ℕ) (hf : Fits k f (B.eval k)) :
    Fits k (relevant k f Q s) ((queryPoly B).eval k) := by
  intro i
  unfold relevant
  by_cases h : belowQuota k f s Q
  · simp only [ite_eq_left h]
    rw [query_eval]
    exact (translate (native k) (publicSamples k) (show modulus k = 2^width k by
      unfold modulus; rfl) (fun x ↦ f x i) (hf i) (0,sig s)).budget (Nat.le_succ _)
  simp only [ite_eq_right h]
  exact (Builds.constant _ _).budget (Nat.zero_le _)

theorem relevant_linear : linearRate k (relevant k f Q) = remainder k f Q := by
  rw [linear_average,remainder]
  apply congrArg (expectation _)
  funext t
  rw [genuine_linear]
  by_cases h : belowQuota k f t Q
  · simp only [relevant,ite_eq_left h]
  simp only [linearAt,relevant_at,h,false_and,ite_false,expectation_const]

theorem relevant_transfer (hl : Hard size) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal
      |remainder j (F j) Q - packedRate j (relevant j (F j) Q)|) := by
  simp_rw [← relevant_linear]
  exact linear_transfer hl (queryPoly B) (fun j ↦ relevant j (F j) Q)
    (fun j t ↦ relevant_fits j _ t Q B (hf j))

theorem packed_form :
    packedRate k G =
      expectation ($ᵗ HType) fun H ↦ expectation (seeds k) fun Y ↦
        expectation Z fun E ↦ expectation err fun e ↦ expectation secrets fun t ↦
          if G t (save (embedRows k Y * H + E,liftRecord k (counts k Y t) ᵥ* H + e)) = t
          then (1:ℝ) else 0 := by
  have he (A B : AType) : mix k allCols A B = A := by ext; simp [mix]
  have hb (a b : Body k) : joinBody k allCols a b = a := by ext; simp [joinBody]
  simp only [packedRate,compressed,he,hb,Affine.Lossy.check,PartialSearch.event,
    probOutput_pure,apply_ite ENNReal.toReal,ENNReal.toReal_one,ENNReal.toReal_zero,
    true_eq_decide_iff,strip_save,expectation_const,counts_eq]
  apply congrArg (expectation _)
  funext H
  apply congrArg (expectation _)
  funext Y
  apply congrArg (expectation _)
  funext E
  rw [swap secrets]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
