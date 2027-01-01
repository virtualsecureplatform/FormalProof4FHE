module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshReceipts

@[expose] public section
/-! The projected port can respond only at the two verified forwarding calls. -/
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

open Loop Loop.Wiring Loop.Wiring.Prelude
open Erasure (Base Annotation instrument Note)
open Logged (Router Script)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop : Base T}
    {radix : Radix} {other : Other} {actions : Parents.ParentMethods T}
    {mode : Logged.Method α T} {tagged : Note α}
open Cells (Services Choice)
open Erasure (State project)
open HayateFlow (Cursor)
open HayateRustTokens (Token)
open Wire (Bytes)
variable {svc : Services α T} {name : String}
    {s₀ s₁ : State α T} {c : Call α}

def Routed (i j : Nat) : Logged.Method α T → Prop
  | .reject => True
  | .script _ => port i j = false
  | .pcs .. => port i j = true

theorem routed_choice (choice : Choice α T i j mem req) :
    Routed i j (choice.method start) := by
  cases choice <;> first | exact trivial | assumption

theorem routed_silent {res : Option Reply} (ordinary : port i j = false) :
    Routed (α := α) i j (StdLib.method start res) := by
  cases res <;> first | exact trivial | exact ordinary

theorem routed_local (ordinary : port i j = false) :
    Routed (α := α) i j (Parents.localMethod actions i j start mem req) := by
  unfold Parents.localMethod
  split <;> first | exact trivial | exact ordinary

def assembled (radix : Radix) (other : Other) (svc : Services α T) :=
  Parents.scans radix other (Parents.withParents svc.parents svc.router)

theorem route_table (radix : Radix) (other : Other) (svc : Services α T)
    (i j : Nat) (start : Base T) (mem : Heap) (req : Request) :
    Routed i j ((assembled radix other svc).select i j start mem req) := by
  cases active : port i j with
  | true =>
    simp only [port,Cells.deferred,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at active
    rcases active with ⟨rfl|rfl,rfl⟩
    · exact routed_choice (svc.select plainEntry.id 0 start mem req)
    exact routed_choice (svc.select liftEntry.id 0 start mem req)
  | false =>
    simp only [assembled,Parents.scans,Middle.install,StdLib.install,Prelude.install,
      Parents.withParents,Services.router]
    repeat' first
      | exact trivial
      | exact routed_silent active
      | exact routed_local active
      | exact routed_choice _
      | split

end Fresh
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
