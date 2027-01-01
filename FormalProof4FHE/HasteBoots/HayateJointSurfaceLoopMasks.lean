module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopWalk

@[expose] public section
/-! Check all transitions of both range loops and the three prefix scans against the release block successors. -/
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

/-- One bit per raw block number. The four sets describe the blocks
on a route to the selected transcript append. Their union need not
include the error exits. The kernel checks every possible edge below. -/
def regions (first second third final j : Nat) : Phase :=
  if first.testBit j then .row 0
  else if second.testBit j then .row 1
  else if third.testBit j then .row 2
  else if final.testBit j then .complete
  else .away

/-- Fused PBS iterates over the gate range. Blocks 93, 107 and 122
compare coefficients, the final accumulator and borrow commitments. -/
def rotation : Diagram where
  width := 3
  once := false
  phase := regions 0x110889440000000257aa6a5a974b49edb6a4425
    0x884000000000000000000000000 0x4840000000000000000000000000000
    0x121128000000000000000000000
  action src dst :=
    if src = 93 ∧ dst = 98 then .test 0
    else if src = 107 ∧ dst = 114 then .test 1
    else if src = 122 ∧ dst = 126 then .test 2
    else if src = 86 ∧ dst = 87 then .close
    else .keep

/-- The prefix verifier uses three slice predicates once. -/
def prefixScan : Diagram where
  width := 3
  once := true
  phase := regions 0x1ea554baa6a5a974b49a8425 0x3c00000000000000000000000
    0x1f8000000000000000000000000 0x244112bb6fd400000000000000000000000000
  action src dst :=
    if src = 92 ∧ dst = 94 then .test 0
    else if src = 97 ∧ dst = 99 then .test 1
    else if src = 104 ∧ dst = 106 then .test 2
    else .keep

/-- Both batched entry versions use the same switching function. -/
def switching : Diagram where
  width := 2
  once := false
  phase := regions 0x45366cd9224844892a000022108444aae91522e48aa2d13555554895
    0x21080000000000000000000000000000000000 0 0x955000000000000000000000000
  action src dst :=
    if src = 133 ∧ dst = 139 then .test 0
    else if src = 149 ∧ dst = 153 then .test 1
    else if src = 95 ∧ dst = 96 then .close
    else .keep

set_option maxHeartbeats 90000000 in
theorem rotation_ok : legal rotation fused.id 104 = true := by decide +kernel

set_option maxHeartbeats 90000000 in
theorem prefix_ok : legal prefixScan prefixed.id 149 = true := by decide +kernel

set_option maxHeartbeats 90000000 in
theorem switching_ok : legal switching keyBatch.id 107 = true := by decide +kernel

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
