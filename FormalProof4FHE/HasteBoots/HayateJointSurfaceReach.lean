module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceOuter

@[expose] public section
/-! Generate the set of represented private frames from the concrete child requests reached on the public path. -/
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
variable {gs : List Guard} {span : HayateRustRun.Span α S}
open HayateRustUllbcEffects (Path)
open HayateRustUllbcRelocate (push)
open HayateRustUllbcWriteback (Updates)
variable {loans : List Path}
abbrev Decode (α S : Type) := Nat → Call α → Passage S → Call α

structure Input (α S : Type) where
  api : Surface
  start : S
  heap : Heap
  gates : Nat
  stop : S
  call : Call α

variable {pick : Decode α S} {input : Input α S}

def markAt (pick : Decode α S) (i : Nat) (a : Call α) (p : Passage S) :
    HayateRustRun.Span α S := ⟨pick i a p,p.start,p.stop⟩

/-- Only the forwarded entry and its successful private calls are
reachable. Recursive callers pass the actual heap and argument list after
operand moves. -/
inductive Reach (lib : Imports S) (pick : Decode α S) (input : Input α S) :
    Nat → S → Heap → List Datum → Reply → S → Call α → Prop
  | first :
    Reach lib pick input input.api.id input.start
      (Port.initial input.api input.gates input.heap) (Port.forwarded input.api input.gates)
      Port.success input.stop input.call
  | child {fuel depth i k : Nat} {x y : S} {mem post : Heap} {xs : List Datum}
      {ans : Reply} {a : Call α} {ps : List (Passage S)} {p : Passage S}
      {ref : SiteRef} {ev : Receipt}
      (parent : Reach lib pick input i x mem xs ans y a)
      (frame : Frame lib fuel depth i x mem xs post ans y) (reply : passed i post)
      (path : Execution (handler lib fuel depth) lib.cleanup i post y
        (some 0) (enter i mem xs) x ps)
      (seen : p ∈ ps)
      (called : Tick.call ref true (markAt pick i a p) ∈ p.notes i (markAt pick i a p))
      (link : (site i ref).target = .body k) (event : p.event = some ev) :
    Reach lib pick input k p.start ev.taken ev.request.values ev.answer p.stop (pick i a p)

def visible (lib : Imports S) (pick : Decode α S) (input : Input α S) : View α S where
  represents := Reach lib pick input
  decode := pick
  invariant _ _ _ _ _ _ _ _ := True

/-- The source checks only the actual call arguments, returned storage
and per-call primitive semantics. An internal call needs no separate
representation witness. -/
structure Operands (pick : Decode α S) (lib : Imports S) (m : Model α) (fx : Effects α S)
    (fuel depth i : Nat) (a : Call α) (p : Passage S) (reg : Journal α) : Prop where
  changes : Changes lib fuel depth i p
  branches : guards (methods i) m a reg (p.notes i (markAt pick i a p))
  args : ∀ ref, Tick.call ref true (markAt pick i a p) ∈ p.notes i (markAt pick i a p) →
    Dispatch (methods i) m a reg ref (pick i a p)
  primitive : ∀ ref, Tick.call ref true (markAt pick i a p) ∈ p.notes i (markAt pick i a p) →
    ∀ name, (site i ref).target = .foreign name →
    m.primitive name (pick i a p) ∧ fx.leaf name (pick i a p) p.start p.stop

theorem Operands.visited
    (root : Reach lib pick input i x mem xs ans y a)
    (frame : Frame lib fuel depth i x mem xs post ans y) (ret : passed i post)
    (trace : Execution (handler lib fuel depth) lib.cleanup i post y (some 0) (enter i mem xs) x ps)
    (mem_p : p ∈ ps) (step : Operands pick lib m fx fuel depth i a p reg) :
    Visited (visible lib pick input) lib m fx fuel depth i a p reg := by
  refine ⟨step.changes,step.branches,?_⟩
  intro ref hit
  refine ⟨step.args ref hit,?_⟩
  change (visible lib pick input).requests m fx p (site i ref).target (pick i a p) p.start p.stop
  cases dest : (site i ref).target with
  | foreign name => exact step.primitive ref hit name dest
  | body k => exact ⟨rfl,rfl,fun _ ev => Reach.child root frame ret trace mem_p hit dest ev⟩

end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
