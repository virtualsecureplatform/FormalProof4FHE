module
public import FormalProof4FHE.HasteBoots.HayateRustValueBlocks
public import FormalProof4FHE.HasteBoots.HayateRustStores
public import FormalProof4FHE.HasteBoots.HayateRustSource.Snapshots

@[expose] public section
/-!
# Returns from arbitrary stacks of verifier frames
-/
namespace FormalProof4FHE.HasteBoots.HayateRustStack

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
/-- Run the source blocks with a register bank initialized from the
    frame's arguments. Foreign operations and method-specific effects
    use their own semantics. The depth counts nested frames, with no
    bound imposed on accepting runs. -/
def Executes (model : Model α) (fx : Effects α S) : Nat → Invoke α S
  | 0, _, _, _, _ => False
  | _+1, .foreign name, a, x, y => model.primitive name a ∧ fx.leaf name a x y
  | depth+1, .body i, a, x, y =>
    model.primitive (library i).name a ∧
    ∃ (u : Register) (ts : Log α S),
      HayateRustValueBlocks.Execute (registers i) (methods i) model a (Executes model fx depth)
        1 u (initial (registers i) a) x ts y ∧
      fx.region (library i) a x y (events ts)

def Accepts (model : Model α) (fx : Effects α S) : Invoke α S :=
  fun fn a x y => ∃ depth, Executes model fx depth fn a x y

variable {fx : Effects α S} {target : Target}

theorem stores (h : Accepts model fx target a x y) :
    HayateRustStores.Accepts model fx target a x y := by
  obtain ⟨depth,h⟩ := h
  refine ⟨depth,?_⟩
  induction depth generalizing target a x y with
  | zero => cases h
  | succ depth ih =>
    cases target with
    | foreign _ => exact h
    | body i =>
      obtain ⟨given,u,ts,exec,sem⟩ := h
      have convert : ∀ {fn c u t}, Executes model fx depth fn c u t →
          HayateRustStores.Executes model fx depth fn c u t := fun h => ih h
      obtain ⟨j,proof⟩ := exec.symbolic convert (snapshots_valid i) (fun _ => initial_correct)
      exact ⟨given,u,ts,j,proof,sem⟩

theorem control (h : Accepts model fx target a x y) :
    HayateRustControl.Accepts model fx target a x y :=
  HayateRustStores.control (stores h)

theorem normal (h : Accepts model fx target a x y) :
    Run library model fx target a x y :=
  HayateRustStores.normal (stores h)
end
end FormalProof4FHE.HasteBoots.HayateRustStack
