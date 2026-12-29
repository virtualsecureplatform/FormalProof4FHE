module
public import FormalProof4FHE.HasteBoots.HayateRustAtFrame
public import FormalProof4FHE.HasteBoots.HayateRustForkWalk

@[expose] public section
/-!
# Bound child costs on the calls visible at a return
-/
namespace FormalProof4FHE.HasteBoots.HayateRustExpenses

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open HayateRustRun HayateRustOperands HayateRustDataFlow
open HayateRustAvailable (Log)
open HayateRustSnapshots HayateRustCells
open HayateRustFrozen
open HayateRustValueReads
open HayateRustSwitches
open HayateRustControlValues
open HayateRustRegisterView
open HayateRustProjectTags
open HayateRustOutcomes HayateRustJumps
open HayateRustInstructions
open HayateRustMachinePath HayateRustSource
open HayateRustForkWalk (enough total)
open HayateRustForks (cost credit)
open HayateRustBranches (begin_frame)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {model : Model α} {a : Call α} {m : Method} {i : Nat} {x y : S}
    {r : Register} {ts : Log α S} {invoke : Invoke α S}
    {cmp : HayateRustComparators.Operations α} {g : OperandRule α}
theorem visible (ts : Log α S) :
    ((events ts).map fun e => cost (m.sites e.letter).target).sum = total m ts := by
  unfold total
  induction ts with
  | nil => rfl
  | cons h t ih =>
    rw [events,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    rw [← ih]
    cases h <;> rfl

theorem expenses (reflect : HayateRustComparators.Reflects cmp)
    (exec : Path g cmp (HayateRustSource.tags i) (producers i) (registers i) (methods i)
      model a invoke 1 r (initial (registers i) a) x ts y) :
    total (methods i) ts ≤ credit i 1 := by
  have same : ∀ {fn c u t}, invoke fn c u t → invoke fn c u t := fun h => h
  have ok := branches_valid i
  have empty : (branches i).known 1 = none := Option.isNone_iff_eq_none.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have path := exec.control reflect same (comparisons_valid i) (views_valid i)
  obtain ⟨actual,proof,eventsEq⟩ := path.values same ok (by rw [empty];trivial)
  obtain ⟨j,proof⟩ := proof.symbolic same (snapshots_valid i) (fun _ => initial_correct)
  have checked := assignments_checked i
  have init := initialized_registers i
  have good := proof.verified checked init (begin_frame checked)
    (HayateRustDefined.restrict (HayateRustDefined.inputs _)
      (beq_iff_eq.mp (Bool.and_eq_true_iff.mp init).1))
  obtain ⟨path,reads⟩ := good.performed same checked (begin_frame checked)
  rw [← visible,← eventsEq,visible]
  exact enough path
end
end FormalProof4FHE.HasteBoots.HayateRustExpenses
