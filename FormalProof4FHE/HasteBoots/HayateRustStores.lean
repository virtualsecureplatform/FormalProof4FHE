module
public import FormalProof4FHE.HasteBoots.HayateRustActiveRegisters
public import FormalProof4FHE.HasteBoots.HayateRustControl
public import FormalProof4FHE.HasteBoots.HayateRustSource.Initialized

@[expose] public section
/-!
# Acceptance from Rust block execution with register assignments

Only register numbers at the actual assignment sites occur in the
execution rule. Initialization, the join equations and their expanded
call arguments are derived from the generated block certificates.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustStores

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open HayateRustProvenance HayateRustRun HayateRustOperands
open HayateRustAvailable (Log)
open HayateRustBranches
open HayateRustLocalSteps (Perform)
open HayateRustRegisterReads
open HayateRustSource
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {model : Model α} {a c : Call α} {m : Method} {q : Equations}
    {p : HayateRustAssignments.Program} {k : Partition} {pc dst : Nat} {b : Bool} {f : Locals}
    {j l : Journal α} {ref : SiteRef} {x y : S} {ts : Log α S} {invoke : Invoke α S}
def Executes (model : Model α) (fx : Effects α S) : Nat → Invoke α S
  | 0, _, _, _, _ => False
  | _+1, .foreign name, a, x, y => model.primitive name a ∧ fx.leaf name a x y
  | depth+1, .body i, a, x, y =>
    model.primitive (library i).name a ∧
    ∃ (u : Register) (ts : Log α S) (j : Journal α),
      HayateRustActiveRegisters.Execute (registers i) (methods i) model a (Executes model fx depth) 1 u
        (start (registers i)) (fun _ => none) x ts y j ∧
      fx.region (library i) a x y (events ts)

def Accepts (model : Model α) (fx : Effects α S) : Invoke α S :=
  fun fn a x y => ∃ depth, Executes model fx depth fn a x y

variable {fx : Effects α S} {target : Target}

theorem control (h : Accepts model fx target a x y) :
    HayateRustControl.Accepts model fx target a x y := by
  obtain ⟨depth,h⟩ := h
  refine ⟨depth,?_⟩
  induction depth generalizing target a x y with
  | zero => cases h
  | succ depth ih =>
    cases target with
    | foreign _ => exact h
    | body i =>
      obtain ⟨given,u,ts,j,exec,sem⟩ := h
      have checked := assignments_checked i
      have convert : ∀ {fn c u t}, Executes model fx depth fn c u t →
          HayateRustControl.Executes model fx depth fn c u t := fun h => ih h
      have init := initialized_registers i
      have good := exec.verified checked init (begin_frame checked)
        (HayateRustDefined.restrict (HayateRustDefined.inputs _)
          (beq_iff_eq.mp (Bool.and_eq_true_iff.mp init).1))
      obtain ⟨path,reads⟩ := good.performed convert checked (begin_frame checked)
      exact ⟨given,u,ts,j,path,reads,sem⟩

theorem normal (h : Accepts model fx target a x y) :
    Run library model fx target a x y :=
  HayateRustControl.normal (control h)
end
end FormalProof4FHE.HasteBoots.HayateRustStores
