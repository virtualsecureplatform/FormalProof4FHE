module
public import FormalProof4FHE.HasteBoots.HayateRustExecution

@[expose] public section
/-!
# Effects that depend on the other calls in the same Rust frame
-/
namespace FormalProof4FHE.HasteBoots.HayateRustAtFrame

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
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {model : Model α} {a c : Call α} {m : Method}
    {p : HayateRustAssignments.Program} {pc dst bits n : Nat} {f : Locals}
    {j l : Journal α} {ref : SiteRef} {x y : S} {ts : Log α S} {invoke : Invoke α S}
variable {bank : Bank α} {slot : Option Nat} {returned : Value α} {w : Option Term}
    {op : Instruction} {bits' : Nat}
variable {r t : Register} {bb : Block} {dest : Destinations}
    {xs ys : Log α S} {ops : List Instruction}
variable {code : MethodCode} {k : Certificate} {tag : Option Producer}
    {old : Option Fact} {d i : Nat}
variable {shape : Views} {rhs : Rhs} {n₀ : Nat}
variable {how : Poll} {failed : Bool} {worker : Option SiteRef} {v : Span α S}
variable {cmp : HayateRustComparators.Operations α}
variable {g : OperandRule α}

variable {other : Invoke α S} {finalBank : Bank α}

/-- A change of child semantics only has to hold on calls made in the
    current invocation, including the actual frame-local operand values. -/
def Transfers (m : Method) (invoke other : Invoke α S) (xs : Log α S) :=
  ∀ e ∈ events xs, e.passed = true → invoke (m.sites e.letter).target
      e.data.call e.data.start e.data.stop →
    other (m.sites e.letter).target e.data.call e.data.start e.data.stop

theorem Transfers.split (h : Transfers m invoke other (xs ++ ys)) :
    Transfers m invoke other xs ∧ Transfers m invoke other ys := by
  unfold Transfers events at *
  rw [List.flatMap_append] at h
  exact ⟨fun e he => h e (List.mem_append_left _ he),
    fun e he => h e (List.mem_append_right _ he)⟩

theorem calls_map (h : Calls g p m model a invoke bank x ts y)
    (forward : Transfers m invoke other ts) :
    Calls g p m model a other bank x ts y := by
  induction h with
  | done => exact .done _
  | @passed x t ts y ref c args child _ ih =>
    exact .passed args (forward ⟨ref.letter,true,⟨c,x,t⟩⟩ List.mem_cons_self rfl child)
      (ih fun e he => forward e (List.mem_cons_of_mem _ he))
  | failed ref c _ ih =>
    exact .failed ref c (ih fun e he => forward e (List.mem_cons_of_mem _ he))

theorem block_map
    (h : BlockRun g cmp shape code p m model a invoke bb n ops r bank returned x ts t finalBank y)
    (forward : Transfers m invoke other ts) :
    BlockRun g cmp shape code p m model a other bb n ops r bank returned x ts t finalBank y := by
  induction h with
  | nil => exact .nil _ _ _ _ _
  | more run operation now rest ih =>
    exact .more run operation (calls_map now forward.split.1) (ih forward.split.2)

theorem path_map (h : Path g cmp shape code p m model a invoke pc r bank x ts y)
    (forward : Transfers m invoke other ts) :
    Path g cmp shape code p m model a other pc r bank x ts y := by
  induction h with
  | done => exact .done _ _ _
  | enter atBlock run term op edge _ ih =>
    exact .enter atBlock (block_map run forward.split.1.split.1) term op
      (calls_map edge forward.split.1.split.2) (ih forward.split.2)
open HayateRustBranches HayateRustLocalSteps
open HayateRustFlow

structure Facts (model : Model α) (invoke : Invoke α S) (i : Nat)
    (a : Call α) (x y : S) (es : List (Line α S)) : Prop where
  trace : HayateRustFlow.Accepts (library i).code es
  thread : Across x es y
  order : Follows (library i).plan es
  active : ∃ results, Accepts ((library i).active model a results) es ∧ ∀ e ∈ es,
    Bound model a results ((library i).sites e.letter) e.letter e.data.call
  calls : ∀ e ∈ es, invoke ((library i).sites e.letter).target
    e.data.call e.data.start e.data.stop

theorem Facts.bound {es : List (Line α S)} (h : Facts model invoke i a x y es) :
    ∃ results, ∀ e ∈ es, Bound model a results ((library i).sites e.letter) e.letter e.data.call := by
  obtain ⟨r,_,bound⟩ := h.active
  exact ⟨r,bound⟩

theorem facts (reflect : HayateRustComparators.Reflects cmp)
    (exec : Path g cmp (HayateRustSource.tags i) (producers i) (registers i) (methods i)
      model a invoke 1 r (initial (registers i) a) x ts y) :
    Facts model invoke i a x y (events ts) := by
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
  have evals := HayateRustEvaluation.safe same path
    (HayateRustLocalSteps.performed same (follows (operands_checked i) path) reads)
  have code := compiled_methods i
  have valid : HayateRustFlow.Accepts ((library i).active model a (fetch j)) (events actual) := by
    rw [Body.active,← code.control,← code.tests]
    exact HayateRustSimulation.accepting ⟨a,x,x⟩ code.clean path evals.guards
  have trace : HayateRustFlow.Accepts (library i).code (events actual) :=
    accepts_widen (fun _ hm => (List.mem_filter.mp hm).1) valid
  have order := (library i).certified trace
  rw [← eventsEq]
  refine ⟨trace,evals.thread,order,⟨fetch j,valid,?_⟩,?_⟩
  · intro e he
    rw [← code.table]
    exact (evals.calls _ he (order.passed _ he)).1
  · intro e he
    rw [← code.table]
    exact (evals.calls _ he (order.passed _ he)).2
/-- A body may use its own mutable locals while running its children.
    An external operation executes in its caller's frame. -/
abbrev Rule (α S : Type) :=
  Nat → Call α → S → S → List (Line α S) → Prop

def ExecutesWith (g : OperandRule α) (cmp : HayateRustComparators.Operations α) (model : Model α)
    (rule : Rule α S) : Nat → Invoke α S
  | 0, _, _, _, _ => False
  | _+1, .foreign name, a, _, _ => model.primitive name a
  | depth+1, .body i, a, x, y =>
    model.primitive (library i).name a ∧
    ∃ (u : Register) (ts : Log α S),
      Path g cmp (HayateRustSource.tags i) (producers i) (registers i) (methods i) model a
        (ExecutesWith g cmp model rule depth) 1 u (initial (registers i) a) x ts y ∧
      rule i a x y (events ts)

abbrev Executes (cmp : HayateRustComparators.Operations α) (model : Model α)
    (rule : Rule α S) := ExecutesWith general cmp model rule

def ReturnsWith (g : OperandRule α) (cmp : HayateRustComparators.Operations α) (model : Model α)
    (rule : Rule α S) (i : Nat) (a : Call α) (x y : S) : Prop :=
  ∃ depth, ExecutesWith g cmp model rule depth (.body i) a x y

def Returns (cmp : HayateRustComparators.Operations α) (model : Model α)
    (rule : Rule α S) (i : Nat) (a : Call α) (x y : S) : Prop :=
  ∃ depth, Executes cmp model rule depth (.body i) a x y

def External (fx : Effects α S) (i : Nat) (es : List (Line α S)) :=
  ∀ e ∈ es, ∀ name, ((library i).sites e.letter).target = .foreign name →
    fx.leaf name e.data.call e.data.start e.data.stop

variable {rule : Rule α S} {fx : Effects α S}

/-- Only frames can be entry points. A direct foreign call at the root
    would have no owner for a mutable borrow. -/
theorem lower (reflect : HayateRustComparators.Reflects cmp)
    (step : ∀ {invoke i a x y es},
      Facts model invoke i a x y es → rule i a x y es →
      fx.region (library i) a x y es ∧ External fx i es)
    (run : Returns cmp model rule i a x y) :
    HayateRustExecution.Accepts cmp model fx (.body i) a x y := by
  obtain ⟨depth,h⟩ := run
  refine ⟨depth,?_⟩
  induction depth generalizing i a x y with
  | zero => cases h
  | succ depth ih =>
    obtain ⟨prim,u,xs,path,sem⟩ := h
    obtain ⟨frame,external⟩ := step (facts reflect path) sem
    refine ⟨prim,u,xs,path_map path ?_,frame⟩
    intro e he _ child
    rw [(compiled_methods i).table] at child ⊢
    cases eq : ((library i).sites e.letter).target with
    | body j =>
      rw [eq] at child
      exact ih child
    | foreign name =>
      rw [eq] at child
      cases depth
      · cases child
      · exact ⟨child,external e he name eq⟩
end
end FormalProof4FHE.HasteBoots.HayateRustAtFrame
