import FormalProof4FHE.LWE.GSWOneCircularHintPatternUniform

/-! # Conjunctions and disjunctions of tests on a common table -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintAgreement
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

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open HintHole (test)

open FirstStable (no)
open Sketch (accept)
open RepeatedTests (both)

/-! ## Conjunctions of randomized readers on a single input -/

section

/-! ## A common input with independent coins for each test -/

section

variable {X : Type}

def every : (n : ℕ) → (Fin n → X → ProbComp Bool) → X → ProbComp Bool
  | 0,_ => fun _ ↦ pure true
  | n+1,G => both (G 0) (every n (fun i ↦ G i.succ))

theorem size_bound {U : Signals X} {a : ℕ} {n : ℕ} {G : Fin n → X → ProbComp Bool}
    (h : ∀ i, Mixture U (G i) a) : Mixture U (every n G) (n*(a+1)) := by
  induction n with
  | zero => exact VoteCurve.constant _ _ _
  | succ n ih =>
    rw [every,show (n+1)*(a+1) = a+n*(a+1)+1 by ring]
    exact RepeatedTests.joint (h 0) (ih (fun i ↦ h i.succ))

theorem pre {Y : Type} (f : Y → X) (n : ℕ) (G : Fin n → X → ProbComp Bool) :
    every n G ∘ f = every n (fun i ↦ G i ∘ f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [every,every,← ih (fun i ↦ G i.succ)]
    rfl

variable [Fintype X]

theorem intersection (μ : ProbComp X) (F G : X → ProbComp Bool) :
    score μ F + score μ G - 1 ≤ score μ (both F G) ∧
    score μ (both F G) ≤ score μ F ∧ score μ (both F G) ≤ score μ G := by
  have hu (x : X) : accept (F x) ∈ Set.Icc (0:ℝ) 1 := VoteCurve.unit _
  have hv (x : X) : accept (G x) ∈ Set.Icc (0:ℝ) 1 := VoteCurve.unit _
  have he (A : X → ProbComp Bool) : score μ A = expectation μ (fun x ↦ accept (A x)) := by
    rw [Extrapolate.score,PartialSearch.event]
    rfl
  simp only [he,RepeatedTests.accept_both]
  constructor
  · rw [← expectation_add,← expectation_const μ 1,← SquaredBias.expectation_sub]
    exact Span.mono_E μ fun x ↦ by nlinarith [(hu x).2,(hv x).2]
  exact ⟨Span.mono_E μ (fun x ↦ mul_le_of_le_one_right (hu x).1 (hv x).2),
    Span.mono_E μ (fun x ↦ mul_le_of_le_one_left (hv x).1 (hu x).2)⟩

theorem upper (μ : ProbComp X) {n : ℕ} (G : Fin n → X → ProbComp Bool) (i : Fin n) :
    score μ (every n G) ≤ score μ (G i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [every]
    have h := (intersection μ (G 0) (every n (fun j ↦ G j.succ))).2
    refine Fin.cases h.1 (fun j ↦ h.2.trans (ih (fun l ↦ G l.succ) j)) i

theorem lower (μ : ProbComp X) {n : ℕ} (G : Fin n → X → ProbComp Bool)
    {δ : ℝ} (h : ∀ i, 1 - score μ (G i) ≤ δ) :
    1 - score μ (every n G) ≤ (n:ℝ)*δ := by
  induction n with
  | zero => simp [every,Extrapolate.score]
  | succ n ih =>
    have hx := ih (fun i ↦ G i.succ) (fun i ↦ h i.succ)
    have ht := (intersection μ (G 0) (every n (fun j ↦ G j.succ))).1
    rw [every,Nat.cast_succ]
    linarith [h 0]

end

end

/-! ## Disjunctions of randomized readers on one table -/

section

/-! ## Disjunction using the same table for every candidate -/

section

variable {X : Type}

def anyYes {n : ℕ} (G : Fin n → X → ProbComp Bool) :=
  no (every n (fun i ↦ no (G i)))

theorem either_size {U : Signals X} {a : ℕ} {n : ℕ} {G : Fin n → X → ProbComp Bool}
    (h : ∀ i, Mixture U (G i) a) : Mixture U (anyYes G) (n*(a+1+1)+1) :=
  FirstStable.flip (size_bound (fun i ↦ FirstStable.flip (h i)))

theorem either_pre {Y : Type} (f : Y → X) {n : ℕ} (G : Fin n → X → ProbComp Bool) :
    anyYes G ∘ f = anyYes (fun i ↦ G i ∘ f) := by
  rw [anyYes,anyYes,show (fun i ↦ no (G i ∘ f)) = (fun i ↦ no (G i) ∘ f) by rfl,
    ← pre f n (fun i ↦ no (G i))]
  rfl

variable [Fintype X]

theorem complement (μ : ProbComp X) (F : X → ProbComp Bool) :
    score μ (no F) = 1 - score μ F := HintVote.decision μ false F

theorem either_lower (μ : ProbComp X) {n : ℕ} (G : Fin n → X → ProbComp Bool) (i : Fin n) :
    score μ (G i) ≤ score μ (anyYes G) := by
  have h := upper μ (fun j ↦ no (G j)) i
  rw [complement] at h
  rw [anyYes,complement]
  linarith

theorem either_upper (μ : ProbComp X) {n : ℕ} (G : Fin n → X → ProbComp Bool)
    {δ : ℝ} (h : ∀ i, score μ (G i) ≤ δ) : score μ (anyYes G) ≤ (n:ℝ)*δ := by
  rw [anyYes,complement]
  exact lower μ _ (fun i ↦ by rw [complement,sub_sub_cancel]; exact h i)

end

end

end FormalProof4FHE.LWE.GSWOneCircular.HintAgreement
