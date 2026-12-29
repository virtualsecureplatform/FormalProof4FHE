module
public import FormalProof4FHE.HasteBoots.HayateRustInstructions

@[expose] public section
/-!
# Rust verifier paths with no guard or tag-agreement premises
-/
namespace FormalProof4FHE.HasteBoots.HayateRustMachinePath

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

inductive BlockRun (g : OperandRule α) (cmp : HayateRustComparators.Operations α) (shape : Views) (code : MethodCode) (p : HayateRustAssignments.Program) (m : Method)
    (model : Model α) (a : Call α) (invoke : Invoke α S) (bb : Block) :
    Nat → List Instruction → Register → Bank α → Value α → S → Log α S →
    Register → Bank α → S → Prop
  | nil (n u z prev x : _) : BlockRun g cmp shape code p m model a invoke bb n [] u z prev x [] u z x
  | more {op ops n u v w z z' prev x t y xs ys : _}
      (run : Advance shape model a z (p.write bb.number n) (code.write bb.number n) u op xs v)
      (operation : HayateRustComparators.instruction cmp m xs
        (tags shape (assign model a op (p.write bb.number n) z (direct prev xs op)) v) op)
      (now : Calls g p m model a invoke z x xs t)
      (rest : BlockRun g cmp shape code p m model a invoke bb (n+1) ops v
        (assign model a op (p.write bb.number n) z (direct prev xs op)) (result xs)
        t ys w z' y) :
      BlockRun g cmp shape code p m model a invoke bb n (op :: ops) u z prev x (xs ++ ys) w z' y

inductive Path (g : OperandRule α) (cmp : HayateRustComparators.Operations α) (shape : Views) (code : MethodCode) (p : HayateRustAssignments.Program) (m : Method)
    (model : Model α) (a : Call α) (invoke : Invoke α S) :
    Nat → Register → Bank α → S → Log α S → S → Prop
  | done (u z x : _) : Path g cmp shape code p m model a invoke 0 u z x [] x
  | enter {bb u v bank bank' x t z y dst xs ys zs : _}
      (atBlock : bb ∈ m.blocks)
      (run : BlockRun g cmp shape code p m model a invoke bb 0 bb.instructions u bank (.fields [])
        x xs v bank' t)
      (term : Jump m.checked (tags shape bank' v) bb.endOp ys dst)
      (operation : HayateRustComparators.exit cmp m ys (tags shape bank' v) bb.endOp)
      (localStep : Calls g p m model a invoke bank' t ys z)
      (next : Path g cmp shape code p m model a invoke dst v bank' z zs y) :
      Path g cmp shape code p m model a invoke (bb.number+1) u bank x (xs ++ ys ++ zs) y

variable {other : Invoke α S} {finalBank : Bank α}

theorem BlockRun.control
    (h : BlockRun g cmp shape code p m model a invoke bb n ops r bank returned x ts t finalBank y)
    (compares : HayateRustComparators.Reflects cmp)
    (forward : ∀ {target c x y}, invoke target c x y → other target c x y)
    (operators : ops.all (HayateRustComparators.tested m) = true)
    (valid : scan shape p code bb.number n ops = true) :
    HayateRustRegisterPath.BlockRun code p m model a other bb n ops
      (tags shape bank r) bank returned x ts (tags shape finalBank t) finalBank y := by
  induction h with
  | nil => exact .nil _ _ _ _ _
  | @more op ops n u v w z z' prev x mid y xs ys run operation now rest ih =>
    obtain ⟨test,more⟩ := Bool.and_eq_true_iff.mp operators
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨step,typed⟩ := run.registers head prev
    have eq := HayateRustComparators.assigned compares step test operation
    exact .more step (now.observed eq forward) typed (ih more tail)

theorem Path.control
    (h : Path g cmp shape code p m model a invoke pc r bank x ts y)
    (compares : HayateRustComparators.Reflects cmp)
    (forward : ∀ {target c x y}, invoke target c x y → other target c x y)
    (operators : HayateRustComparators.valid m = true)
    (cert : HayateRustRegisterView.valid shape p code m = true) :
    HayateRustRegisterPath.Path code p m model a other pc (tags shape bank r) bank x ts y := by
  induction h with
  | done => exact .done _ _ _
  | enter atBlock run term operation edge next ih =>
    obtain ⟨body,finish⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp operators _ atBlock)
    have eq := HayateRustComparators.jumped compares term finish operation
    exact .enter atBlock (run.control compares forward body (List.all_eq_true.mp cert _ atBlock)) term
      (edge.observed eq forward) ih
end
end FormalProof4FHE.HasteBoots.HayateRustMachinePath
