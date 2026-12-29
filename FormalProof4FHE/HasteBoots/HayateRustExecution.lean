module
public import FormalProof4FHE.HasteBoots.HayateRustMachinePath
public import FormalProof4FHE.HasteBoots.HayateRustRuntime
public import FormalProof4FHE.HasteBoots.HayateRustSource.Views
public import FormalProof4FHE.HasteBoots.HayateRustSource.Operators

@[expose] public section
/-!
# Source execution with computed registers and successful nested calls
-/
namespace FormalProof4FHE.HasteBoots.HayateRustExecution

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open HayateRustRun HayateRustOperands HayateRustDataFlow
open HayateRustAvailable (Log)
open HayateRustSnapshots HayateRustCells
open HayateRustFrozen
open HayateRustValueReads
open HayateRustSource
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {model : Model α} {a c : Call α} {m : Method}
    {p : HayateRustAssignments.Program} {pc dst bits n : Nat} {f : Locals}
    {j l : Journal α} {ref : SiteRef} {x y : S} {ts : Log α S} {invoke : Invoke α S}
/-- Rust comparison and call return tags are computed at their producing
    instructions. Foreign operations and method-specific effects
    use their own semantics. The depth counts nested frames, with no
    bound imposed on accepting runs. -/
def Executes (cmp : HayateRustComparators.Operations α) (model : Model α) (fx : Effects α S) : Nat → Invoke α S
  | 0, _, _, _, _ => False
  | _+1, .foreign name, a, x, y => model.primitive name a ∧ fx.leaf name a x y
  | depth+1, .body i, a, x, y =>
    model.primitive (library i).name a ∧
    ∃ (u : Register) (ts : Log α S),
      HayateRustMachinePath.Path HayateRustInstructions.general cmp (tags i) (producers i) (registers i) (methods i) model a (Executes cmp model fx depth)
        1 u (initial (registers i) a) x ts y ∧
      fx.region (library i) a x y (events ts)

def Accepts (cmp : HayateRustComparators.Operations α) (model : Model α) (fx : Effects α S) : Invoke α S :=
  fun fn a x y => ∃ depth, Executes cmp model fx depth fn a x y

variable {cmp : HayateRustComparators.Operations α} {fx : Effects α S} {target : Target}

theorem runtime (reflect : HayateRustComparators.Reflects cmp)
    (h : Accepts cmp model fx target a x y) :
    HayateRustRuntime.Accepts model fx target a x y := by
  obtain ⟨depth,h⟩ := h
  refine ⟨depth,?_⟩
  induction depth generalizing target a x y with
  | zero => cases h
  | succ depth ih =>
    cases target with
    | foreign _ => exact h
    | body i =>
      obtain ⟨given,u,ts,exec,sem⟩ := h
      have convert : ∀ {fn c u t}, Executes cmp model fx depth fn c u t →
          HayateRustRuntime.Executes model fx depth fn c u t := fun h => ih h
      exact ⟨given,_,ts,exec.control reflect convert (comparisons_valid i) (views_valid i),sem⟩

theorem control (reflect : HayateRustComparators.Reflects cmp)
    (h : Accepts cmp model fx target a x y) :
    HayateRustControl.Accepts model fx target a x y :=
  HayateRustRuntime.control (runtime reflect h)

theorem normal (reflect : HayateRustComparators.Reflects cmp)
    (h : Accepts cmp model fx target a x y) :
    Run library model fx target a x y :=
  HayateRustRuntime.normal (runtime reflect h)
end
end FormalProof4FHE.HasteBoots.HayateRustExecution
