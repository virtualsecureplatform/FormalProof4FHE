module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopProducer

@[expose] public section
/-! The range, vector and slice imports used by the projected batch checks. -/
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

namespace StdLib
open HayateRustUllbcEval (vectorLen)

def range (start stop : Nat) := Datum.data 144 none [.bits start,.bits stop]

def next (j n : Nat) : Reply :=
  if j < n then ⟨.data 169 (some 1) [.bits j],[.update (.arg 0) (range (j+1) n)]⟩
  else ⟨.data 169 (some 0) [],[]⟩

def advance (mem : Heap) : List Datum → Option Reply
  | [.pointer addr none] => do
    let .data 144 none [.bits k,.bits n] ← addr.load mem | none
    return next k n
  | _ => none

def length (mem : Heap) : List Datum → Option Reply
  | [ptr] => do
    let n ← vectorLen mem ptr
    if n < 2^64 then some ⟨.bits n,[]⟩ else none
  | _ => none

def index (mem : Heap) : List Datum → Option Reply
  | [.pointer a none,.bits j] => do
    let .vector rows ← a.load mem | none
    if j < rows.length then some ⟨.pointer (.element a j) none,[]⟩ else none
  | _ => none

def sliceView (mem : Heap) : List Datum → Option Reply
  | [.pointer a none] => do
    let .vector rows ← a.load mem | none
    return ⟨.pointer a (some rows.length),[]⟩
  | _ => none

def iterator (a : HayateRustUllbcHeap.Address) (n j : Nat) : Datum := .tuple [.pointer a (some n),.bits j]

def iter : List Datum → Option Reply
  | [.pointer a (some n)] => some ⟨iterator a n 0,[]⟩
  | _ => none

def vectorSize : Datum → Option Nat
  | .vector row => some row.length
  | _ => none

/-- Captures of the three length predicates in the v17 rotation check. -/
def bound (mem : Heap) (a : HayateRustUllbcHeap.Address) : Nat → Option Nat
  | 569 => do
    let .bits d ← a.load mem | none
    return unsigned .usize (2*d + 1)
  | 570 => do
    let .bits n ← (HayateRustUllbcHeap.Address.field a (.adt 47 none) 0).load mem | none
    return unsigned .usize (2*n)
  | 571 => do
    let .bits n ← a.load mem | none
    return n
  | _ => none

/-- The iterator advances through the first mismatching row, or to the
end. Each invocation in this preflight uses a fresh slice iterator. -/
def checkedRows (a : HayateRustUllbcHeap.Address) (n w : Nat) (widths : List Nat) : Reply :=
  let bad := fun j => j != w
  let stop := min n (widths.findIdx bad + 1)
  ⟨.bits (widths.any bad).toNat,[.update (.arg 0) (iterator a n stop)]⟩

def inspect (fn : Nat) (mem : Heap) : List Datum → Option Reply
  | [.pointer it none,.data tag none [.pointer cap none]] => do
    if tag + 181 ≠ fn then none else
    let .tuple [.pointer a (some n),.bits 0] ← it.load mem | none
    let .array rows ← (HayateRustUllbcHeap.Address.slice a n).load mem | none
    let widths ← rows.mapM vectorSize
    let w ← bound mem cap fn
    return checkedRows a n w widths
  | _ => none

def apply (fn : Nat) (mem : Heap) (args : List Datum) : Option Reply :=
  match fn with
  | 86 | 87 => length mem args
  | 156 | 160 => index mem args
  | 157 => match args with
    | [v] => some ⟨v,[]⟩
    | _ => none
  | 158 => advance mem args
  | 178 | 194 => sliceView mem args
  | 401 | 568 => iter args
  | 569 | 570 | 571 => inspect fn mem args
  | _ => none

def site : Nat → Nat → Option Nat
  | 6,79 | 6,88 | 6,114 | 20,84 | 20,124 | 20,139 | 7,99 => some 156
  | 6,98 => some 160
  | 6,81 | 6,90 | 6,119 | 20,88 | 20,129 | 20,144 | 7,100 => some 86
  | 6,103 => some 87
  | 6,83 | 20,91 => some 157
  | 6,85 | 20,94 => some 158
  | 7,89 | 7,101 => some 194
  | 7,94 => some 178
  | 7,90 | 7,102 => some 568
  | 7,95 => some 401
  | 7,91 => some 569
  | 7,96 => some 570
  | 7,103 => some 571
  | _,_ => none

def Realizes (lib : Imports S) :=
  ∀ i j fn x mem req ans y, site i j = some fn → req.func = .direct fn →
    lib.foreign i j x mem req = some (ans,y) → apply fn mem req.values = some ans

end StdLib

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
