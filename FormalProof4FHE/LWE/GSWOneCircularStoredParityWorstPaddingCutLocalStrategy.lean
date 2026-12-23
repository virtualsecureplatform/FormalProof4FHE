import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutLive

/-! # Local strategies and their circuit upper bound -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n : ℕ}

variable {d : ℕ} (Q : Questions k n) (F : System k → Bool) (X : System k)

/-- Different positions can have different accepting witnesses. The strategy
must keep every retained answer when a new question replaces one slot. -/
def localStrategy (d : ℕ) :=
  ∃ A : Set (AnswerSlots n d), (fun _ ↦ none) ∈ A ∧
    (∀ p ∈ A, ∃ Y₁ t, F (labelInput k t Y₁) = true ∧ answers k Q p Y₁ t) ∧
    (∀ p ∈ A, ∀ j i v, Q.visible i → p j = some (i,v) → Q.read i X = v) ∧
    (∀ p ∈ A, ∀ j i, ∃ v, Function.update p j (some (i,v)) ∈ A) ∧
    (∀ p ∈ A, ∀ a b, (∀ Y₁ t, F (labelInput k t Y₁) = true → answers k Q p Y₁ t →
      answers k Q a Y₁ t ∨ answers k Q b Y₁ t) → a ∈ A ∨ b ∈ A)

theorem strategy_of_cover (h : caseCover k (questionCases k Q F d) X = true) :
    localStrategy k Q F X d := by
  refine ⟨{p | liveAnswer k Q F X p},?_,fun _ hp ↦ live_witness k Q F X hp,
    fun _ hp ↦ live_visible k Q F X hp,fun _ hp ↦ live_extend k Q F X hp,
    fun _ hp _ _ ↦ live_split k Q F X hp⟩
  intro he
  have hr := (saturated_cases k (questionCases k Q F d) X
    (questionCases k Q F d).root).mpr he
  simp [caseCover,hr] at h

theorem strategy_mass (d : ℕ) :
    uniformMass k {Y₁ | ¬localStrategy k Q F Y₁ d} ≤
      1 - uniformMean k (caseCover k (questionCases k Q F d)) := by
  unfold uniformMass uniformMean
  conv_rhs => lhs; rw [← Finset.expect_const (Finset.univ_nonempty (α := System k)) (1:ℝ)]
  rw [← Finset.expect_sub_distrib]
  apply Finset.expect_le_expect
  intro Y₁ _
  cases h : caseCover k (questionCases k Q F d) Y₁
  · split <;> simp
  simp [strategy_of_cover k Q F Y₁ h]

noncomputable def strategyCost (L : Polynomial ℕ) (d : ℕ) :=
  closureCost ((L*2+1)^(d+1)+1)

theorem strategy_gates (L : Polynomial ℕ) (h : n = L.eval k) (d : ℕ) :
    Builds (systemWires k) {caseCover k (questionCases k Q F d)} ((strategyCost L d).eval k) := by
  apply case_gates
  simp [slotCount,h]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
