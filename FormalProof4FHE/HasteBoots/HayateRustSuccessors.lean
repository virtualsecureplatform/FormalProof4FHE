module
public import FormalProof4FHE.HasteBoots.HayateRustLoans

@[expose] public section
/-!
# Transfer conditions at the actual call boundaries of a verifier invocation
-/
namespace FormalProof4FHE.HasteBoots.HayateRustSuccessors

open HayateRustFlow HayateRustCalls HayateRustRun HayateRustAtFrame
open HayateRustSource
open HayateRustInstructions HayateRustOperands HayateRustLoans
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {es : List (Line α S)} {model : Model α} {a : Call α}
variable {i : Nat} {x y : S} {cmp : HayateRustComparators.Operations α}
    {b : Book} {tag : S → Bool} {finish : Bool}
abbrev Condition (α S : Type) := Nat → Call α → S → S → Prop

def enters (pres : Condition α S) : Invoke α S
  | .body i, a, x, y => pres i a x y
  | .foreign _, _, _, _ => True

/-- Propagate verified preconditions through every reachable child,
including repeated visits to a callsite and parallel workers. -/
theorem descend {g : OperandRule α} {pre : Condition α S} {src dst : Rule α S}
    (step : ∀ {j c s t es},
      src j c s t es → pre j c s t →
        dst j c s t es ∧ ∀ e ∈ es, enters pre ((library j).sites e.letter).target
          e.data.call e.data.start e.data.stop)
    (entry : ReturnsWith g cmp model src i a x y) (begin : pre i a x y) :
    ReturnsWith g cmp model dst i a x y := by
  obtain ⟨n,run⟩ := entry
  refine ⟨n,?_⟩
  induction n generalizing i a x y with
  | zero => cases run
  | succ n ih =>
    obtain ⟨prim,r,ts,path,sem⟩ := run
    obtain ⟨new,inner⟩ := step sem begin
    refine ⟨prim,r,ts,path_map path ?_,new⟩
    intro e he _ child
    have ready := inner e he
    rw [(compiled_methods i).table] at child ⊢
    cases eq : ((library i).sites e.letter).target with
    | body j =>
      rw [eq] at child ready
      exact ih ready child
    | foreign name =>
      rw [eq] at child
      cases n
      · cases child
      · exact child
def Aligned (b : Book) (tag : S → Bool) (i : Nat) (es : List (Line α S)) :=
  ∀ e ∈ es, linked b i e.letter = true ∧
    (useAt b i e.letter).effect.step (tag e.data.start) = some (tag e.data.stop)

def Returned (b : Book) (tag : S → Bool) (i : Nat) (es : List (Line α S)) :=
  ∀ e ∈ es, ∀ value,
    (useAt b i e.letter).effect.step (tag e.data.start) = some value → tag e.data.stop = value

theorem aligned (flow : Across x es y)
    (order : Session b i (tag x) es finish) (evidence : Returned b tag i es) :
    Aligned b tag i es ∧ tag y = finish := by
  induction flow with
  | nil =>
    cases order
    exact ⟨(fun _ mem => nomatch mem),rfl⟩
  | @cons s t u es l flag c rest ih =>
    cases order with
    | @call e _ _ z _ loan step tail =>
      have eq : tag t = z := evidence _ List.mem_cons_self z step
      subst z
      obtain ⟨done,last⟩ := ih tail (fun e mem => evidence e (List.mem_cons_of_mem _ mem))
      refine ⟨?_,last⟩
      intro e mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact ⟨loan,step⟩
      exact done e mem

def Applicable (b : Book) (tag : S → Bool) : Condition α S :=
  fun j _ x _ => ∃ value, (b j).summary.effect.step (tag x) = some value

theorem children (h : Aligned b tag i es) :
    ∀ e ∈ es, enters (Applicable b tag) ((library i).sites e.letter).target
      e.data.call e.data.start e.data.stop := by
  intro e he
  have step := (h e he).2
  unfold useAt at step
  cases eq : ((library i).sites e.letter).target with
  | foreign => trivial
  | body j =>
    rw [eq] at step
    exact ⟨_,step⟩
end
end FormalProof4FHE.HasteBoots.HayateRustSuccessors
