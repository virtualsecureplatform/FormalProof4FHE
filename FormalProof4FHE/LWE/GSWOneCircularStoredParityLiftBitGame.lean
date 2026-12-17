import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftStar

/-! # The original two games differ exactly through one-bit prediction -/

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

noncomputable def baseline (D : ViewObserver k) :=
  expectation (source k) fun x ↦
    if x.1 i then readout k D x.2 else 1 - readout k D x.2

theorem calibration_zero (D : ViewObserver k) :
    baseline k i D - 1/2 = contrast k i 0 (readout k D) := by
  rw [baseline,← fair k i (mean k (readout k D))]
  simp only [source,Pair.instanceDraw,Span.bind_E,expectation_pure]
  rw [← SquaredBias.expectation_sub]
  apply congrArg (expectation _)
  funext s
  rw [Public.swap]
  simp only [centered,atSecret,Pi.zero_apply,add_zero]
  cases h : s i
  · simp only [Bool.false_eq_true,ite_false,SquaredBias.expectation_sub,expectation_const]
    ring
  rfl

noncomputable def distance (D : Batch k → ℝ) := gap k Q D - gap k 0 D

noncomputable def difference (D : Batch k → ℝ) := contrast k i Q D - contrast k i 0 D

theorem distance_eq (D : ViewObserver k) :
    |distance k (readout k D)| = advantage (native k) N (publicSamples k) (fresh k) D := by
  rw [distance,key_law,zero_law,sub_sub_sub_cancel_right]
  rfl

theorem difference_eq (D : ViewObserver k) :
    difference k i (readout k D) = forecast k i D - baseline k i D := by
  rw [difference,← calibration,← calibration_zero,sub_sub_sub_cancel_right]

variable (idx : ∀ j, Fin (dimension j))

def SamePrediction : Prop :=
  ∀ (P : Polynomial ℕ) (D : ∀ j, ViewObserver j), Small D P →
    negligible (fun j ↦ ENNReal.ofReal |forecast j (idx j) (D j) - baseline j (idx j) (D j)|)

theorem circular_iff_difference : Circular ↔ SamePrediction idx := by
  have hd : Circular ↔ Secure distance := by
    unfold Secure
    simp_rw [distance_eq]
    rfl
  have hp : SamePrediction idx ↔ Secure (fun j ↦ difference j (idx j)) := by
    unfold Secure
    simp_rw [difference_eq]
    rfl
  rw [hd,hp]
  constructor
  · intro h
    apply transport idx h
    intro j D
    rw [difference,divide,divide]
    simp only [distance,SquaredBias.expectation_sub]
    ring
  intro h
  apply transport idx h
  intro j D
  rw [distance,recover j (idx j),recover j (idx j)]
  simp only [difference,SquaredBias.expectation_sub]
  ring

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage
