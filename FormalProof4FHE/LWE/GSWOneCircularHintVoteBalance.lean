import FormalProof4FHE.LWE.GSWOneCircularHintHoleUniform

/-! # Orienting and combining two votes on a common table -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintVote
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open TriangleCenter (yes)

open TriangleWeak (levels)

open RepeatedTests (both)
open FirstStable (no)
open Sketch (accept)

/-! ## Testing both possible endpoint values on a single table -/

section

/-! ## A disjunction on a common input with an optional complement -/

section

variable {X : Type}

def direct (r : Bool) (x : ℝ) := if r then x else 1-x

def orient (r : Bool) (F : X → ProbComp Bool) := if r then F else no F

def either (F : Bool → X → ProbComp Bool) :=
  no (both (no (F false)) (no (F true)))

theorem decision [Fintype X] (μ : ProbComp X) (r : Bool) (F : X → ProbComp Bool) :
    score μ (orient r F) = direct r (score μ F) := by
  cases r
  · simp only [orient,direct,Bool.false_eq_true,↓reduceIte]
    unfold score
    rw [PartialSearch.event,PartialSearch.event]
    change (expectation μ fun x ↦ accept (no F x)) = 1 - expectation μ (fun x ↦ accept (F x))
    simp only [FirstStable.complement,SquaredBias.expectation_sub,expectation_const]
  rfl

theorem deviation (r : Bool) (x y : ℝ) : |direct r x - direct r y| = |x-y| := by
  cases r
  · simp only [direct,Bool.false_eq_true,↓reduceIte,sub_sub_sub_cancel_left,abs_sub_comm y x]
  rfl

theorem point (F : Bool → X → ProbComp Bool) (a : Bool) (x : X) :
    accept (F a x) ≤ accept (either F x) ∧
      accept (either F x) ≤ accept (F false x) + accept (F true x) := by
  have h₀ : accept (F false x) ∈ Set.Icc (0:ℝ) 1 := VoteCurve.unit _
  have h₁ : accept (F true x) ∈ Set.Icc (0:ℝ) 1 := VoteCurve.unit _
  simp only [either,FirstStable.complement,RepeatedTests.accept_both]
  cases a <;> constructor <;> nlinarith [h₀.1,h₀.2,h₁.1,h₁.2]

theorem lower [Fintype X] (μ : ProbComp X) (F : Bool → X → ProbComp Bool) (a : Bool) :
    score μ (F a) ≤ score μ (either F) := by
  simp only [score,PartialSearch.event]
  exact Span.mono_E μ (fun x ↦ (point F a x).1)

theorem upper [Fintype X] (μ : ProbComp X) (F : Bool → X → ProbComp Bool) :
    score μ (either F) ≤ score μ (F false) + score μ (F true) := by
  simp only [score,PartialSearch.event,← expectation_add]
  exact Span.mono_E μ (fun x ↦ (point F false x).2)

theorem direction {U : Signals X} {F : X → ProbComp Bool} {b : ℕ} (r : Bool)
    (hf : Mixture U F b) : Mixture U (orient r F) (b+1) := by
  cases r
  · exact FirstStable.flip hf
  exact TableMoment.grow hf (by omega)

theorem build {U : Signals X} {F : Bool → X → ProbComp Bool} {b : ℕ}
    (hf : ∀ a, Mixture U (F a) b) : Mixture U (either F) (b+1+(b+1)+1+1) :=
  FirstStable.flip (RepeatedTests.joint (FirstStable.flip (hf false)) (FirstStable.flip (hf true)))

end

end

/-! ## Orientation and score calibration for the two endpoint tests -/

section

/-! ## Calibrating the two votes at complementary means -/

section

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "offer" => ViewObserver k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "honest" => GSWOneCircular.real (native k) (dimension k) (publicSamples k)
  (IntervalCover.noise k)
local notation "src" => IntervalTriangle.source k
local notation "coin" => ($ᵗ IntervalTriangle.Table k)
local notation "cost" => FirstMask.price (aux k) (Nat.choose (aux k) 2) (width (FreeSet.index k))

noncomputable def polarity (r : ℕ) (F : offer) :=
  decide (SumVotes.right k r F ≤ SumVotes.left k r F)

noncomputable def target (r : ℕ) (F : offer) :=
  direct (polarity k r F) (SumVotes.left k r F)

noncomputable def reference (r : ℕ) (F : offer) :=
  direct (polarity k r F) (SumVotes.right k r F)

theorem difference (r : ℕ) (F : offer) :
    target k r F - reference k r F = TriangleWeak.outcome k r F := by
  change direct _ (SumVotes.left k r F) - direct _ (SumVotes.right k r F) =
    |SumVotes.left k r F - SumVotes.right k r F|
  by_cases h : SumVotes.right k r F ≤ SumVotes.left k r F
  · simp [direct,polarity,h,abs_of_nonneg (sub_nonneg.mpr h)]
  rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
  simp [direct,polarity,h]

theorem balance (hv : B ≤ v) (r : ℕ) (F : offer) :
    |target k r F + reference k r F - 1| ≤ TriangleWeak.drift k r := by
  let A := honest >>= F
  let D := fair >>= F
  let C := VoteCurve.toss A D
  let α := VoteCurve.curve (levels k r) (yes C) (yes A)
  let β := VoteCurve.curve (levels k r) (yes C) (yes D)
  have ha : |SumVotes.left k r F - α| ≤
      2^(levels k r)*IntervalTriangle.cost k :=
    VoteCurve.transport src (TriangleShuffle.reader k F) C A (levels k r)
      (TriangleShuffle.source k hv F)
  have hb : |SumVotes.right k r F - β| ≤
      2^(levels k r)*IntervalTriangle.cost k :=
    VoteCurve.transport coin (TriangleShuffle.reader k F) C D (levels k r)
      (TriangleShuffle.reference k F)
  have hz : α + β = 1 := by
    unfold α β C VoteCurve.curve
    rw [VoteCurve.toss_eq,show yes D-(yes A+yes D)/2 = -(yes A-(yes A+yes D)/2) by
      ring,VoteCurve.reflect]
    ring
  rw [abs_le] at ha hb ⊢
  unfold target reference direct TriangleWeak.drift
  split <;> constructor <;> linarith

end

end

end FormalProof4FHE.LWE.GSWOneCircular.HintVote
