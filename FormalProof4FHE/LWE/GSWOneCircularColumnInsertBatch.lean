import FormalProof4FHE.LWE.GSWOneCircularMaskRefreshBound
import FormalProof4FHE.LWE.GSWOneCircularSplitLiftBatch

/-! # A stable test needs only its live LWE columns -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ColumnInsert
open OracleComp Matrix
open scoped FormalProof4FHE
open GSWSelfKey Prediction
open Finset
open Extrapolate (score)
open Recycle (rows)
open NativePad (avg_prod)
open TriangleCenter (yes)
open MaskRefresh (Stable)
open IntervalCover (errors)

section

variable {q d l m n : ℕ} [NeZero q]
variable {t : ℕ} {H : Finset (Fin m)}
local notation "Idx" => ({j // j ∈ H} ↪ Fin t)
local notation "R" => ZMod q
local notation "Small" => BatchTranscript (ZMod q) d m
local notation "Check" => BatchTranscript (ZMod q) d m → ProbComp Bool
local notation "Col" a:arg => Fin a → Fin d → ZMod q
local notation "From" => BatchTranscript (ZMod q) d t
local notation "Body" => Fin m → ZMod q

/-! ## Inserting independent columns at any chosen positions -/

variable {α : Type}

/-- Insert distinct input columns at the requested positions. -/
def put (e : Idx) (X : Fin t → α) (U : Fin m → α) (j : Fin m) :=
  if h : j ∈ H then X (e ⟨j,h⟩) else U j

noncomputable def swap (e : Idx) (p : (Fin t → α) × (Fin m → α)) :=
  (fun i ↦ if h : i ∈ Set.range e then p.2 (Classical.choose h).val else p.1 i,
    put e p.1 p.2)

theorem back (e : Idx) (p : (Fin t → α) × (Fin m → α)) (j : ↥H) :
    (swap e p).1 (e j) = p.2 j.val := by
  simp [swap]

theorem twice (e : Idx) : Function.Involutive (swap (α := α) e) := by
  intro p
  apply Prod.ext
  · funext i
    by_cases h : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := h
      rw [back]
      simp [swap,put,j.property]
    · simp only [swap,h,↓reduceDIte]
  funext j
  change put e _ _ j = _
  by_cases h : j ∈ H
  · simp only [put,h,↓reduceDIte,back]
  · simp [swap,put,h]

theorem uniform [Fintype α] [Nonempty α] (e : Idx) (F : (Fin m → α) → ℝ) :
    (𝔼 X : Fin t → α, 𝔼 U : Fin m → α, F (put e X U)) = 𝔼 A, F A := by
  have he := Fintype.expect_equiv (twice (α := α) e).toPerm
    (fun p ↦ F (put e p.1 p.2)) (fun p ↦ F p.2) (fun _ ↦ rfl)
  rw [avg_prod,avg_prod] at he
  simpa only [expect_const univ_nonempty] using he

/-! ## Reducing a stable test to the requested columns -/

/-- Unused masks are independent coins, and their responses are set
to zero. The latter is valid only for a stable observer. -/
def fill (e : Idx) (U : Col m) (X : From) : Small :=
  (rows (put e (rows.symm X.1) U),put e X.2 0)

def run (e : Idx) (K : Check) (X : From) : ProbComp Bool := do
  let U ← $ᵗ (Col m)
  K (fill e U X)

theorem average {α : Type} [Fintype α] [Nonempty α] (e : Idx)
    (K : Check) (h : Stable H K)
    (f : (Col t) → (Fin t → α) → Fin t → R)
    (g : (Col m) → (Fin m → α) → Fin m → R)
    (he : ∀ X x U y j (hj : j ∈ H),
      f X x (e ⟨j,hj⟩) = g (put e X U) (put e x y) j) :
    (𝔼 X, 𝔼 x, yes (run e K (rows X, f X x))) =
      𝔼 A, 𝔼 a, yes (K (rows A, g A a)) := by
  have hw (X : Col t) (x : Fin t → α) (U : Col m) :
      yes (K (fill e U (rows X, f X x))) =
        𝔼 y, yes (K (rows (put e X U),g (put e X U) (put e x y))) := by
    rw [← expect_const (ι := Fin m → α) univ_nonempty (yes (K (fill e U (rows X,f X x))))]
    refine expect_congr rfl fun y _ ↦ ?_
    exact h (rows (put e X U)) (put e (f X x) 0) _ fun j hj ↦ by
      simp only [put,hj,↓reduceDIte]
      exact he X x U y j hj
  simp only [run,PublicSubset.uniform,hw]
  rw [← uniform (α := Fin d → R) e (fun A ↦ 𝔼 a, yes (K (rows A,g A a)))]
  refine expect_congr rfl fun X _ ↦ ?_
  rw [expect_comm]
  refine expect_congr rfl fun U _ ↦ ?_
  exact uniform e (fun a ↦ yes (K (rows (put e X U),g (put e X U) a)))

/-! ## Exact score identities for both ordinary LWE distributions -/

theorem real (e : Idx) (s : Bits d) (ρ : ℕ) (K : Check) (h : Stable H K) :
    score (Tangent.Twin.fixed (UniformInterval.draw q ρ) t s) (run e K) =
      score (Tangent.Twin.fixed (UniformInterval.draw q ρ) m s) K := by
  rw [SplitLift.tickets,SplitLift.tickets]
  refine average (α := Fin (2*ρ+1)) e K h
    (fun A a ↦ binaryEmbed s ᵥ* rows A + errors ρ a)
    (fun A a ↦ binaryEmbed s ᵥ* rows A + errors ρ a) ?_
  intro X x U y j hj
  change (binaryEmbed s ⬝ᵥ X (e ⟨j,hj⟩) + UniformInterval.value q ρ (x (e ⟨j,hj⟩))) =
    (binaryEmbed s ⬝ᵥ put e X U j + UniformInterval.value q ρ (put e x y j))
  simp [put,hj]

theorem fair_score (K : Check) :
    score ($ᵗ Small) K = 𝔼 A : Col m, 𝔼 y : Body, yes (K (rows A,y)) := by
  change yes (($ᵗ Small) >>= K) = _
  rw [PublicSubset.uniform,avg_prod]
  symm
  exact Fintype.expect_equiv rows _ _ (fun _ ↦ rfl)

theorem fair (e : Idx) (K : Check) (h : Stable H K) :
    score ($ᵗ From) (run e K) = score ($ᵗ Small) K := by
  rw [fair_score,fair_score]
  refine average (α := R) e K h (fun _ y ↦ y) (fun _ y ↦ y) ?_
  intro X x U y j hj
  simp [put,hj]

/-- The observer on the short table gets no values from the secret.
The simulation has exactly the original ordinary LWE advantage. -/
theorem advantage (e : Idx) (ρ : ℕ) (K : Check) (h : Stable H K) :
    LearningWithErrors.realAdvantage (binary d t (UniformInterval.draw q ρ)) (run e K) =
      LearningWithErrors.realAdvantage (binary d m (UniformInterval.draw q ρ)) K := by
  rw [BlockLWE.comparison,BlockLWE.comparison,BlockLWE.average,BlockLWE.average,fair e K h]
  simp only [real e _ ρ K h]

end

end FormalProof4FHE.LWE.GSWOneCircular.ColumnInsert
