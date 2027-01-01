module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsLocals

@[expose] public section
/-! Certify every predecessor from the public entry to the next call. -/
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
namespace Parents
open Loop Loop.Wiring Loop.Wiring.Prelude
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcRelocate (value push)
variable {m₀ m₁ m₂ m₃ : Heap} {a₀ a₁ : Addr} {ev : Receipt} {P : Nat → Heap → Prop}
    {keep : List Nat} {pcs : List Nat}

def batchPath : List Nat := [0,2,4,6,8,9,12,16,19,21,23,26,30,33,35,37,39,40,41,42,44,48]

def batchPrior : Incoming
  | 2 => some 0
  | 4 => some 2
  | 6 => some 4
  | 8 => some 6
  | 9 => some 8
  | 12 => some 9
  | 16 => some 12
  | 19 => some 16
  | 21 => some 19
  | 23 => some 21
  | 26 => some 23
  | 30 => some 26
  | 33 => some 30
  | 35 => some 33
  | 37 => some 35
  | 39 => some 37
  | 40 => some 39
  | 41 => some 40
  | 42 => some 41
  | 44 => some 42
  | 48 => some 44
  | 51 => some 48
  | _ => none

set_option maxHeartbeats 120000000 in
theorem Before.v16_path (run : Before lib v16.id 51 mem after) :
    Walk lib v16.id batchPath mem after :=
  run.walk (back := batchPrior) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxHeartbeats 120000000 in
theorem Before.batch16_path (run : Before lib batch16.id 51 mem after) :
    Walk lib batch16.id batchPath mem after :=
  run.walk (back := batchPrior) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxHeartbeats 120000000 in
theorem Before.general_path (run : Before lib general.id 51 mem after) :
    Walk lib general.id batchPath mem after :=
  run.walk (back := batchPrior) (by decide +kernel) (by decide) (by decide +kernel)

def wiringPath : List Nat := [0,2,4,6,7,10]

def wiringPrior : Incoming
  | 2 => some 0
  | 4 => some 2
  | 6 => some 4
  | 7 => some 6
  | 10 => some 7
  | 14 => some 10
  | _ => none

set_option maxHeartbeats 120000000 in
theorem Before.wired_path (run : Before lib wired.id 14 mem after) :
    Walk lib wired.id wiringPath mem after :=
  run.walk (back := wiringPrior) (by decide +kernel) (by decide) (by decide +kernel)

def nandPath : List Nat := [0,2,4,5,8]

def nandPrior : Incoming
  | 2 => some 0
  | 4 => some 2
  | 5 => some 4
  | 8 => some 5
  | 12 => some 8
  | _ => none

set_option maxHeartbeats 120000000 in
theorem Before.v17_path (run : Before lib v17.id 12 mem after) :
    Walk lib v17.id nandPath mem after :=
  run.walk (back := nandPrior) (by decide +kernel) (by decide) (by decide +kernel)

def keysPath : List Nat := []

def keysPrior : Incoming
  | _ => none

set_option maxHeartbeats 120000000 in
theorem Before.handoffs_path (run : Before lib handoffs.id 0 mem after) :
    Walk lib handoffs.id keysPath mem after :=
  run.walk (back := keysPrior) (by decide +kernel) (by decide) (by decide +kernel)

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
