module
public import FormalProof4FHE.HasteBoots.HayateRustAtFrame

@[expose] public section
/-!
# Derive child results before composing the caller's effects
-/
namespace FormalProof4FHE.HasteBoots.HayateRustFrameResults

open HayateRustMir HayateRustAtFrame HayateRustCalls HayateRustSource HayateRustRun HayateRustOperands
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {model : Model α} {a : Call α}
    {x y : S} {i : Nat}
abbrev Post (α S : Type) := Nat → Call α → S → S → Prop

def ensures (p : Post α S) : Invoke α S
  | .body i, a, x, y => p i a x y
  | .foreign _, _, _, _ => True

variable {post : Post α S} {cmp : HayateRustComparators.Operations α}
    {rule : Rule α S} {fx : Effects α S}

theorem refineWith {g : HayateRustInstructions.OperandRule α} {target : Rule α S} (reflect : HayateRustComparators.Reflects cmp)
    (step : ∀ {i a x y es},
      Facts model (ensures post) i a x y es → rule i a x y es →
      target i a x y es ∧ post i a x y)
    (run : ReturnsWith g cmp model rule i a x y) :
    ReturnsWith g cmp model target i a x y ∧ post i a x y := by
  obtain ⟨depth,h⟩ := run
  suffices ExecutesWith g cmp model target depth (.body i) a x y ∧ post i a x y from
    ⟨⟨_,this.1⟩,this.2⟩
  induction depth generalizing i a x y with
  | zero => cases h
  | succ depth ih =>
    obtain ⟨prim,u,xs,path,sem⟩ := h
    have localFacts := facts reflect path
    have children : Facts model (ensures post) i a x y (events xs) := by
      refine ⟨localFacts.trace,localFacts.thread,localFacts.order,localFacts.active,?_⟩
      intro e he
      have call := localFacts.calls e he
      cases eq : ((library i).sites e.letter).target with
      | foreign => trivial
      | body j =>
        rw [eq] at call
        exact (ih call).2
    obtain ⟨new,result⟩ := step children sem
    refine ⟨⟨prim,u,xs,path_map path ?_,new⟩,result⟩
    intro e he _ child
    rw [(compiled_methods i).table] at child ⊢
    cases eq : ((library i).sites e.letter).target with
    | body j =>
      rw [eq] at child
      exact (ih child).1
    | foreign name =>
      rw [eq] at child
      cases depth
      · cases child
      · exact child

theorem refine {target : Rule α S} (reflect : HayateRustComparators.Reflects cmp)
    (step : ∀ {i a x y es},
      Facts model (ensures post) i a x y es → rule i a x y es →
      target i a x y es ∧ post i a x y)
    (run : Returns cmp model rule i a x y) :
    Returns cmp model target i a x y ∧ post i a x y :=
  refineWith (g := HayateRustInstructions.general) reflect step run

theorem transfer (reflect : HayateRustComparators.Reflects cmp)
    (step : ∀ {i a x y es},
      Facts model (ensures post) i a x y es → rule i a x y es →
      fx.region (library i) a x y es ∧ External fx i es ∧ post i a x y)
    (run : Returns cmp model rule i a x y) :
    HayateRustExecution.Accepts cmp model fx (.body i) a x y ∧ post i a x y := by
  let target : Rule α S := fun i a x y es =>
    fx.region (library i) a x y es ∧ External fx i es
  have checked : Returns cmp model target i a x y ∧ post i a x y := by
    apply refine reflect _ run
    intro i a x y es facts sem
    obtain ⟨frame,external,h⟩ := step facts sem
    exact ⟨⟨frame,external⟩,h⟩
  exact ⟨lower reflect (fun _ h => h) checked.1,checked.2⟩
end
end FormalProof4FHE.HasteBoots.HayateRustFrameResults
