module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshEffects

@[expose] public section
/-! Reduce ordinary operands to the selected expressions and tests in the current block. -/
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
variable {pick : Decode α S} {entry : Input α S}
namespace Fresh
variable {dst idx : Nat} {span : HayateRustRun.Span α S}
    {pre restSteps : List (Passage S)}

open HayateRustCalls (Expr)
variable {es : List Expr}

/-- Positions erased from the operand projection have no condition.
A recorded argument is checked at its actual Rust index. -/
def Fields (m : Model α) (a : Call α) (reg : Journal α) (c : Call α)
    (base : Nat) (es : List Expr) :=
  ∀ n e, es[n]? = some e → e ≠ .hole → HayateRustOperands.Operand m a reg c (base+n) e

theorem Fields.list (ok : Fields m a reg action idx es) :
    HayateRustOperands.Operands m a reg action idx es := by
  induction es generalizing idx with
  | nil => trivial
  | cons e es ih =>
    constructor
    · by_cases skip : e = .hole
      · subst e;trivial
      exact ok 0 e rfl skip
    apply ih
    intro n t pos active
    rw [Nat.add_right_comm, Nat.add_assoc]
    exact ok (n+1) t pos active

def Probes (code : Method) (m : Model α) (a : Call α) (reg : Journal α)
    (ticks : StepsOf α S) :=
  ∀ before guard after, ticks = before ++ Tick.test guard :: after →
    let atTest := scan code reg before
    Ready m a atTest guard.expr ∧ HayateRustOperands.evaluate m a atTest guard = true

theorem Probes.tests (ok : Probes code m a reg instr) :
    guards code m a reg instr := by
  induction instr generalizing reg with
  | nil => trivial
  | cons tick rest ih =>
    cases tick with
    | test g =>
      have here := ok [] g rest rfl
      refine ⟨here.1,here.2,ih ?_⟩
      intro before guard after eq
      exact ok (.test g :: before) guard after (congrArg (List.cons _) eq)
    | call ref flag d =>
      rw [guards]
      apply ih
      intro before guard after eq
      exact ok (.call ref flag d :: before) guard after (congrArg (List.cons _) eq)

/-- The data needed at an actual dispatch. The checked graph provides
the operand form and the untouched return slot. -/
structure Inputs (i : Nat) (m : Model α) (a : Call α) (reg : Journal α)
    (ref : SiteRef) (c : Call α) : Prop where
  fields : ∀ es, (site i ref).operands[ref.form]? = some es → Fields m a reg c 0 es
  equal : (site i ref).equal = true → c.arg 0 = c.arg 1

theorem dispatch (top : i < count) (run : Execution h cleanup i post y pc mem x ps)
    (pos : ps = pre ++ p :: restSteps)
    (hit : Tick.call ref true data ∈ p.notes i mark)
    (info : Inputs i m a (scan (methods i) (fun _ => none) (journal i (markAt pick i a) pre))
      ref (pick i a p)) :
    Dispatch (methods i) m a (scan (methods i) (fun _ => none) (journal i (markAt pick i a) pre))
      ref (pick i a p) := by
  obtain ⟨⟨es,get⟩,unused⟩ := available top run pos hit (markAt pick i a)
  exact ⟨⟨es,get,(info.fields es get).list⟩,info.equal,unused⟩

end Fresh
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
