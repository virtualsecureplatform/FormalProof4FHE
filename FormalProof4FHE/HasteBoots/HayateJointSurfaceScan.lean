module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceSparse

@[expose] public section
/-! Recover the Rust return table from markers and derive block execution from individual operand and guard checks. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call Model)
open HayateRustRun (Run Effects)
open HayateRustAccepted (Surface)
open HayateRustUllbc
open HayateRustUllbcProjection (Code Hook compile statements terminator)
open HayateRustUllbcValidation (blockOK table hookOK endOK)
open HayateRustMir (Block Register SiteRef)
open HayateRustOperands (Normal)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 42000
set_option exponentiation.threshold 1024

namespace MachineCode
variable {α S : Type} {i j : Nat} {raw : BasicBlock} {b : Block} {m : Model α} {fx : Effects α S}
    {a : Call α} {s : Surface} {x y : S}
open HayateRustUllbcHeap (Datum Heap Address Root operand read)
open HayateRustUllbcCall (Function Request Reply prepare resolve)
open HayateRustUllbcEffects (effects Change)
open HayateRustUllbcStore (write replace store root_eq)
open HayateRustUllbcMove (take takeAll)
open HayateRustUllbcEval (tagOrBits unsigned)
open HayateRustUllbcExit (Dispose)
variable {k d n u fuel depth : Nat} {inv : Invocation} {req : Request} {ref : SiteRef}
    {mem tail post after : Heap} {v val : Datum} {xs : List Datum} {ans : Reply}
    {cleanup : Dispose} {pc : Option Nat} {op : ResultOp}
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcStore (rebuild away)
variable {slot : Root} {r : Register} {ptr : HayateRustUllbcHeap.Address} {src : Place} {arg : HayateRustUllbc.Operand}
    {args : List HayateRustUllbc.Operand} {tag : Nat} {rhs : HayateRustUllbc.Value} {st : HayateRustUllbc.Step} {ss : List HayateRustUllbc.Step}
open HayateRustUllbcRvalue (borrow aggregate)
open HayateRustUllbcHeap (address)
variable {x₀ x₁ : HayateRustUllbc.Operand} {expr : BinOp} {form : Aggregate} {cv : Cast}
open HayateRustMir (Statement Instruction Tick Steps Workers)
open HayateRustUllbcProjection (assignment lower)
variable {D : Type} {mark : D} {hook : Hook} {last : Bool} {stmt : Statement}
open HayateRustUllbcEffects (destination follow)
open HayateRustUllbcExit (leave readBits drop choose)
open HayateRustMir (Arm Method Terminator Exit markers)
open HayateRustJumps (Jump)
variable {code : Method} {term : Terminator} {exit : End} {cond : HayateRustUllbc.Operand}
    {ts us : List (Tick D)} {cs : List Change} {c : Change} {before : Heap}
open HayateRustUllbcResult (Payload transform)
open HayateRustMir (Callee Poll)
open HayateRustUllbcProjection (regular callee)
variable {f : Payload} {id : Nat} {input : Datum} {rest : List Datum}
variable {lib : Imports S} {h : Handler S} {child : Child S} {current updated resultHeap : Heap}
    {z : S} {meth : Callee}
variable {p p' : Passage S} {ps qs : List (Passage S)} {event : Option Receipt}
    {receipt : Receipt} {gas : Nat}
variable {flag : Bool} {data : D}
open HayateRustOperands (Journal Execute Executes Invoke)
open HayateRustRun (Line)
open HayateRustMir (events)
variable {reg reg' reg'' : Journal α} {instr instr' : List (Tick (HayateRustRun.Span α S))}
    {invoke₁ invoke₂ : Invoke α S} {base : S} {log : List (Line α S)}
    {action : Call α}
variable {view : View α S}
open HayateRustCalls (Guard)
namespace Blocks
open HayateRustOperands (Dispatch Ready evaluate)
abbrev StepsOf (α S : Type) := List (Tick (HayateRustRun.Span α S))
variable {gs : List Guard} {span : HayateRustRun.Span α S}

def writeResult (code : Method) (j : Journal α) (ref : SiteRef) (ok : Bool)
    (c : Call α) := if ok then HayateRustOperands.record code j ref c else j

/-- Recover the table of previous return values directly from the visited
markers. Guard tests and failed calls leave it unchanged. -/
def scan (code : Method) : Journal α → StepsOf α S → Journal α
  | j, [] => j
  | j, .test _ :: ts => scan code j ts
  | j, .call ref ok d :: ts => scan code (writeResult code j ref ok d.call) ts

theorem scan_append (xs ys : StepsOf α S) :
    scan code reg (xs ++ ys) = scan code (scan code reg xs) ys := by
  induction xs generalizing reg with
  | nil => rfl
  | cons tick _ ih => cases tick <;> exact ih

/-- Each branch expression uses only the returns available at its own
position in the block. -/
def guards (code : Method) (m : Model α) (a : Call α) : Journal α → StepsOf α S → Prop
  | _, [] => True
  | j, .test g :: ts => Ready m a j g.expr ∧ HayateRustOperands.evaluate m a j g = true ∧ guards code m a j ts
  | j, .call ref ok d :: ts => guards code m a (writeResult code j ref ok d.call) ts

def calls (code : Method) (m : Model α) (a : Call α) (invoke : Invoke α S)
    (reg : Journal α) (span : HayateRustRun.Span α S) (ts : StepsOf α S) :=
  ∀ ref, Tick.call ref true span ∈ ts →
    Dispatch code m a reg ref span.call ∧
      invoke (code.sites ref.letter).target span.call span.start span.stop

def silent (span : HayateRustRun.Span α S) (ts : StepsOf α S) :=
  events ts = [] → span.stop = span.start

theorem guardSteps (ok : guards code m a reg (gs.map Tick.test : StepsOf α S)) (x : S) :
    Execute code m a invoke₁ reg x (gs.map Tick.test) x reg := by
  induction gs with
  | nil => exact .done _ _
  | cons g gs ih => exact .test ok.1 ok.2.1 (ih ok.2.2)

theorem scan_tests :
    scan code reg (gs.map Tick.test : StepsOf α S) = reg := by
  induction gs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem events_tests : events (gs.map Tick.test : List (Tick D)) = [] := by
  induction gs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem trailing (one : One span instr)
    (test : guards code m a reg (instr ++ gs.map Tick.test))
    (run : calls code m a invoke₁ reg span (instr ++ gs.map Tick.test))
    (idle : silent span (instr ++ gs.map Tick.test)) :
    Execute code m a invoke₁ reg span.start (instr ++ gs.map Tick.test) span.stop
      (scan code reg (instr ++ gs.map Tick.test)) := by
  rcases one with rfl|⟨ref,flag,rfl⟩
  · have eq := idle events_tests
    rw [List.nil_append,scan_tests,eq]
    exact guardSteps test _
  cases flag
  · rw [List.singleton_append,scan,scan_tests]
    exact .failed _ _ (guardSteps test _)
  obtain ⟨arg,step⟩ := run ref List.mem_cons_self
  rw [List.singleton_append,scan,scan_tests]
  exact .passed arg step (guardSteps test _)

theorem Sparse.execute (one : Sparse span instr)
    (test : guards code m a reg instr) (run : calls code m a invoke₁ reg span instr)
    (idle : silent span instr) :
    Execute code m a invoke₁ reg span.start instr span.stop (scan code reg instr) := by
  obtain ⟨pre,post,mid,one,rfl⟩ := one
  rw [List.append_assoc] at test run idle ⊢
  induction pre with
  | nil => exact trailing one test run idle
  | cons g pre ih =>
    exact .test test.1 test.2.1 (ih test.2.2
      (fun ref h => run ref (List.mem_cons_of_mem _ h)) idle)

end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
