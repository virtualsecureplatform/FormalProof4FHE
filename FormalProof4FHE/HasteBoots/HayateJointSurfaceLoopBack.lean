module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopPrevious

@[expose] public section
/-! Check every incoming edge of the preflight spans against the release CFG. -/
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

def fusedBack : Incoming
  | 81 => some 79
  | 83 => some 81
  | 84 => some 83
  | 86 => some 85
  | 88 => some 86
  | 90 => some 88
  | 93 => some 90
  | 98 => some 93
  | 103 => some 98
  | 107 => some 103
  | 114 => some 107
  | 119 => some 114
  | 122 => some 119
  | _ => none

set_option maxHeartbeats 90000000 in
theorem fused_back : uniqueFrom fused.id fusedBack = true := by decide +kernel

def prefixedBack : Incoming
  | 90 => some 89
  | 91 => some 90
  | 92 => some 91
  | 94 => some 92
  | 95 => some 94
  | 96 => some 95
  | 97 => some 96
  | 99 => some 97
  | 100 => some 99
  | 101 => some 100
  | 102 => some 101
  | 103 => some 102
  | 104 => some 103
  | _ => none

set_option maxHeartbeats 90000000 in
theorem prefixed_back : uniqueFrom prefixed.id prefixedBack = true := by decide +kernel

def keyBatchBack : Incoming
  | 88 => some 84
  | 91 => some 88
  | 93 => some 91
  | 95 => some 94
  | 97 => some 95
  | 99 => some 97
  | 101 => some 99
  | 103 => some 101
  | 106 => some 103
  | 110 => some 106
  | 114 => some 110
  | 119 => some 114
  | 124 => some 119
  | 129 => some 124
  | 133 => some 129
  | 139 => some 133
  | 144 => some 139
  | 149 => some 144
  | _ => none

set_option maxHeartbeats 90000000 in
theorem keyBatch_back : uniqueFrom keyBatch.id keyBatchBack = true := by decide +kernel

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
