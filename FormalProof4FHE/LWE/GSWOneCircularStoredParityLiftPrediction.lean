import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftContrast

/-! # Exact connection to prediction on the unchanged stored key -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
variable (i : Fin (dimension k)) (b : Bool)

noncomputable def readout (D : ViewObserver k) (X : Batch k) :=
  Sketch.accept (D (save X))

noncomputable def forecast (D : ViewObserver k) :=
  expectation (target k) fun x ↦
    if x.1 i then readout k D x.2 else 1 - readout k D x.2

def toggle : Secret k ≃ Secret k where
  toFun s j := if j = i then !(s j) else s j
  invFun s j := if j = i then !(s j) else s j
  left_inv s := by funext j; by_cases h : j = i <;> simp [h]
  right_inv s := by funext j; by_cases h : j = i <;> simp [h]

theorem fair (r : ℝ) :
    (expectation ($ᵗ Secret k) fun s ↦ if s i then r else 1 - r) = 1/2 := by
  let F := fun s : Secret k ↦ if s i then r else 1 - r
  have he : expectation ($ᵗ Secret k) F = expectation ($ᵗ Secret k) (fun s ↦ 1 - F s) := by
    rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
    refine congrArg (fun x : ℝ ↦ x / _) ?_
    refine Fintype.sum_equiv (toggle k i) _ _ fun s ↦ ?_
    cases h : s i <;> simp [F,toggle,h]
  rw [SquaredBias.expectation_sub,expectation_const] at he
  change expectation _ F = _
  linarith

theorem calibration (D : ViewObserver k) :
    forecast k i D - 1/2 = contrast k i Q (readout k D) := by
  rw [forecast,target,expectation_map,← fair k i (mean k (readout k D))]
  simp only [source,Pair.instanceDraw,Span.bind_E,expectation_pure,actual,Prod.mk_add_mk,add_zero]
  rw [← SquaredBias.expectation_sub]
  apply congrArg (expectation _)
  funext s
  rw [Public.swap]
  simp only [centered,atSecret,add_assoc]
  cases h : s i
  · simp only [Bool.false_eq_true,ite_false,SquaredBias.expectation_sub,expectation_const]
    ring
  rfl

theorem key_law (D : ViewObserver k) :
    gap k Q (readout k D) =
      Sketch.accept (K >>= D) - Sketch.accept (U >>= D) := by
  rw [gap]
  unfold centered
  rw [SquaredBias.expectation_sub,expectation_const]
  unfold Sketch.accept
  rw [PartialSearch.event,PartialSearch.event,expectation_congr_evalDist (Public.operational k)]
  simp only [ideal,target,expectation_map,source,Pair.instanceDraw,Span.bind_E,expectation_pure,
    actual,Prod.mk_add_mk,add_zero,add_assoc,Public.display,mean,atSecret]
  refine congrArg₂ (· - ·) ?_ rfl
  apply congrArg (expectation _)
  funext s
  rw [Public.swap]
  rfl

theorem zero_law (D : ViewObserver k) :
    gap k 0 (readout k D) =
      Sketch.accept (Z >>= D) - Sketch.accept (U >>= D) := by
  rw [gap]
  unfold centered
  rw [SquaredBias.expectation_sub,expectation_const]
  unfold Sketch.accept
  rw [PartialSearch.event,PartialSearch.event]
  simp only [ideal,zero,embeddedBatchProblem,LearningWithErrors.distr,expectation_map,
    Span.bind_E,expectation_pure,mean,atSecret,Pi.zero_apply,add_zero]
  refine congrArg₂ (· - ·) ?_ rfl
  conv_rhs => rw [Public.swap]
  apply congrArg (expectation _)
  funext s
  rw [Public.swap]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage
