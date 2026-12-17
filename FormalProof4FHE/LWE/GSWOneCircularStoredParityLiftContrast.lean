import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftIncident

/-! # Secret-bit contrast on an arbitrary secret-dependent signal -/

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

def testRow : Secret k := fun j ↦ decide (j = i)

def delta (A : AType) : Batch k :=
  shift k (testRow k i) (fun _ ↦ b) A

theorem eq_bit (s : Secret k) :
    keep k (testRow k i) s = keep k (testRow k i) (fun _ ↦ b) ↔ s i = b := by
  constructor
  · intro h
    simpa [keep,testRow] using congrFun h i
  intro h
  funext j
  by_cases hj : j = i <;> simp [keep,testRow,hj,h]

variable (φ : Secret k → Body k) (D : Batch k → ℝ)

noncomputable def centered (s : Secret k) :=
  expectation noise (fun e ↦ atSecret k D s (e + φ s)) - mean k D

noncomputable def gap :=
  expectation ($ᵗ Secret k) (centered k φ D)

noncomputable def contrast :=
  expectation ($ᵗ Secret k) fun s ↦ if s i then centered k φ D s else -centered k φ D s

theorem center_shift (s : Secret k) :
    (expectation ($ᵗ AType) fun B ↦ centered k φ (fun X ↦ D (X + delta k i b B)) s) =
      if s i = b then centered k φ D s else 0 := by
  simp only [centered,mean_add]
  have he (P : AType → ℝ) (r : ℝ) :
      (expectation ($ᵗ AType) fun B ↦ P B - r) = expectation ($ᵗ AType) P - r := by
    rw [SquaredBias.expectation_sub,expectation_const]
  rw [he,Public.swap]
  simp only [delta,restrict_law,eq_bit]
  split
  · rfl
  rw [expectation_const,sub_self]

theorem isolate :
    (expectation ($ᵗ AType) fun B ↦ gap k φ (fun X ↦ D (X + delta k i b B))) =
      expectation ($ᵗ Secret k) fun s ↦ if s i = b then centered k φ D s else 0 := by
  unfold gap
  rw [Public.swap]
  simp only [center_shift]

theorem sign_isolate :
    (expectation ($ᵗ AType) fun B ↦ contrast k i φ (fun X ↦ D (X + delta k i b B))) =
      expectation ($ᵗ Secret k) fun s ↦
        if s i = b then (if s i then centered k φ D s else -centered k φ D s) else 0 := by
  unfold contrast
  rw [Public.swap]
  apply congrArg (expectation _)
  funext s
  have he := center_shift k i b φ D s
  cases h : s i
  · simp only [Bool.false_eq_true,ite_false]
    have hn (f : AType → ℝ) :
        (expectation ($ᵗ AType) fun B ↦ -f B) = -expectation ($ᵗ AType) f := by
      simp only [expectation,mul_neg,Finset.sum_neg_distrib]
    rw [hn,he,h]
    split <;> simp
  · simp only [ite_true]
    rw [he,h]

theorem divide :
    contrast k i φ D =
      (expectation ($ᵗ AType) fun B ↦ gap k φ (fun X ↦ D (X + delta k i true B))) -
      (expectation ($ᵗ AType) fun B ↦ gap k φ (fun X ↦ D (X + delta k i false B))) := by
  rw [isolate,isolate,← SquaredBias.expectation_sub]
  apply congrArg (expectation _)
  funext s
  cases h : s i <;> simp

theorem recover :
    gap k φ D =
      (expectation ($ᵗ AType) fun B ↦ contrast k i φ (fun X ↦ D (X + delta k i true B))) -
      (expectation ($ᵗ AType) fun B ↦ contrast k i φ (fun X ↦ D (X + delta k i false B))) := by
  rw [sign_isolate,sign_isolate,← SquaredBias.expectation_sub]
  apply congrArg (expectation _)
  funext s
  cases h : s i <;> simp

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage
