module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopStarts
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePreflightBodies

@[expose] public section
/-! Evaluate all four extracted Rust predicates and the projected default value check. -/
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
namespace Loop
variable {target src dst : Nat}
variable {dgm : Diagram} {reqs : Demand}
open HayateRustMir (Destinations)

namespace Callbacks
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcEval (vectorLen)

def element := Addr.root (.allocation 1)

def entryHeap (tag : Nat) (capture : Datum) (row : List Datum) : Heap
  | .localSlot 1 => .pointer (.root (.allocation 0)) none
  | .localSlot 2 => .tuple [.pointer element none]
  | .allocation 0 => .data tag none [.pointer (.root (.allocation 2)) none]
  | .allocation 1 => .vector row
  | .allocation 2 => capture
  | _ => .vacant

/-- A slice predicate can call the two monomorphizations of Vec::len.
All other imports stop this execution. -/
def lengthOnly : Handler Unit := fun _ _ _ mem req =>
  match req.func,req.values with
  | .direct 86,[ptr] | .direct 87,[ptr] =>
    (vectorLen mem ptr).map fun n => (⟨.bits n,[]⟩,())
  | _,_ => none

def execute (b : HayateRustUllbc.Body) (cleanup : Dispose) :
    Nat → Option Nat → Heap → Option Datum
  | _,none,mem => (mem (.localSlot 0)).present
  | 0,some _,_ => none
  | fuel+1,some pc,mem => do
    let raw ← b.blocks.find? (fun r => r.number == pc)
    let (next,post,_) ← block lengthOnly cleanup b.decl raw mem ()
    execute b cleanup fuel next post

/-- The projected backend uses the default CanonicalPcs method. It
accepts every value slice, including an empty one. -/
theorem validate (mem : Heap) (cleanup : Dispose) :
    execute Raw.validateValues cleanup 1 (some 0) mem =
      some (.data 120 (some 0) [.tuple []]) := by
  rfl

def callback (f : HayateRustUllbc.Body) (cleanup : Dispose) (tag : Nat)
    (capture : Datum) (row : List Datum) :=
  execute f cleanup 2 (some 0) (entryHeap tag capture row)

theorem co (row : List Datum) (cleanup : Dispose) :
    callback Raw.coMismatch cleanup 388 (.bits 8) row =
      some (.bits (unequal row.length 17)) := by
  rfl

theorem acc (row rest : List Datum) (cleanup : Dispose) :
    callback Raw.accMismatch cleanup 389 (.data 47 none (.bits 1024 :: rest)) row =
      some (.bits (unequal row.length 2048)) := by
  rfl

theorem borrows (row : List Datum) (n : Nat) (cleanup : Dispose) :
    callback Raw.borrowMismatch cleanup 390 (.bits n) row =
      some (.bits (unequal row.length n)) := by
  rfl

theorem digits (row : List Datum) (n : Nat) (cleanup : Dispose) :
    callback Raw.digitMismatch cleanup 642 (.bits n) row =
      some (.bits (unequal row.length n)) := by
  rfl

end Callbacks

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
