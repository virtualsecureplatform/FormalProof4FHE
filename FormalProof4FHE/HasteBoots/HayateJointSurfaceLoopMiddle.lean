module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopAny

@[expose] public section
/-! Instantiate the shared-reference imports and the two inner iterator adapters on the row paths. -/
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

namespace Middle
open HayateRustUllbcHeap renaming Address → Addr
open Wiring.Scratch (middle receiver writesOnly Protected)
open StdLib (iterator)
def expected : Nat → Nat → Option Nat
  | 6,126 | 20,97 | 20,101 => some 160
  | 6,130 | 20,99 | 20,103 | 20,196 | 20,198 => some 73
  | 6,132 | 20,199 | 20,202 => some 74
  | 20,153 | 20,160 | 20,179 => some 503
  | 20,155 => some 153
  | 20,163 => some 178
  | 20,167 => some 401
  | 20,170 => some 1086
  | 20,182 => some 175
  | 20,189 => some 177
  | 20,195 => some 1088
  | _,_ => none

/-- Shared-reference operations. The value check runs the extracted
trait default. The remaining methods return lengths or borrows. -/
def shared (cleanup : Dispose) (fn : Nat) (mem : Heap) (xs : List Datum) : Option Datum :=
  match fn with
  | 73 | 178 => (StdLib.sliceView mem xs).map Reply.value
  | 74 => Callbacks.execute Raw.validateValues cleanup 1 (some 0) mem
  | 153 => (StdLib.length mem xs).map Reply.value
  | 160 | 503 | 1088 => (StdLib.index mem xs).map Reply.value
  | 175 => do
    let view ← StdLib.sliceView mem xs
    return (← StdLib.iter [view.value]).value
  | 401 => (StdLib.iter xs).map Reply.value
  | _ => none

def pointer (slot : Nat) := Datum.pointer (.root (.localSlot slot)) none

def step (a : Addr) (n k : Nat) : Reply :=
  if k < n then
    ⟨.data 199 (some 1) [.pointer (.element (.slice a n) k) none],
      [.update (.arg 0) (iterator a n (k+1))]⟩
  else ⟨.data 199 (some 0) [],[]⟩

def advance (mem : Heap) : List Datum → Option Reply
  | [.pointer (.root (.localSlot 169)) none] => do
    let .tuple [.pointer a (some n),.bits k] := mem (.localSlot 169) | none
    return step a n k
  | _ => none

def inspect (mem : Heap) : List Datum → Option Reply
  | [.pointer (.root (.localSlot 152)) none,.data 642 none [.pointer cap none]] => do
    let .tuple [.pointer a (some n),.bits 0] := mem (.localSlot 152) | none
    let .array rows ← (Addr.slice a n).load mem | none
    let widths ← rows.mapM StdLib.vectorSize
    let .bits w ← cap.load mem | none
    return StdLib.checkedRows a n w widths
  | _ => none

def perform (cleanup : Dispose) (i j fn : Nat) (mem : Heap) (xs : List Datum) :=
  match i,j,fn with
  | 20,170,1086 => inspect mem xs
  | 20,189,177 => advance mem xs
  | _,_,_ => (shared cleanup fn mem xs).map (fun v => Reply.mk v [])

def evaluate (cleanup : Dispose) (i j : Nat) (mem : Heap) (req : Request) : Option Reply := do
  let fn ← expected i j
  let .direct f := req.func | none
  if f = fn then perform cleanup i j fn mem req.values else none

/-- Block 106 is a nested frame. The ordinary host table is never
queried for that method. -/
theorem nested :
    implementation keyBatch.id 106 (.direct 1079) = some helper26.id ∧
    paths helper26.id = [] ∧ expected keyBatch.id 106 = none :=
  ⟨rfl,rfl,rfl⟩

theorem disjoint (hit : middle i j = true) : StdLib.site i j = none := by
  unfold middle at hit
  split at hit <;> first | rfl | contradiction

end Middle

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
