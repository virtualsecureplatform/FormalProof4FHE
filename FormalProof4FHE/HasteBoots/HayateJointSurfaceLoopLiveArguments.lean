module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopEarlySafe

@[expose] public section
/-! Check the lifetimes of the original arguments and the derived preflight slots. -/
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

namespace Wiring
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcEffects (base)
variable {a₀ a₁ : Addr} {keep : List Nat} {m₀ m₁ m₂ : Heap}

namespace Prelude
variable {Q : Cell} {left : Bool} {root cfg : Addr}
open HayateRustVerifiers (role gates packet)
open Scratch (RotationData SwitchData Protected)
open HayateRustCalls (Value)

open Scratch (unchanged)
variable {back : Incoming} {pcs rest pre : List Nat} {origin : Heap}

def rotEntryPCs : List Nat := [0,2,5,10,14,17,19,21,22,24,25,27,28,30,31,33,34,35,36,39,42,44,45]

set_option maxHeartbeats 200000000 in
theorem rotEntry_ok : rotEntryPCs.all (clear [2,3,4] fused.id) = true := by
  decide +kernel

set_option maxHeartbeats 200000000 in
theorem rotCell_ok : rotPath.all (clear [4] fused.id) = true := by
  decide +kernel

def rotGatesPCs : List Nat := [5,10,14,17,19,21,22,24,25,27,28,30,31,33,34,35,36,39,42,44,45,47,50,52,53,54,56,59,61,63,64,66,69,71,73,74,77]

set_option maxHeartbeats 200000000 in
theorem rotGates_ok : rotGatesPCs.all (clear [11] fused.id) = true := by
  decide +kernel

def rotCfgPCs : List Nat := [50,52,53,54,56,59,61,63,64,66,69,71,73,74,77]

set_option maxHeartbeats 200000000 in
theorem rotCfg_ok : rotCfgPCs.all (clear [57] fused.id) = true := by
  decide +kernel

def rotDigitsPCs : List Nat := [66,69,71,73,74,77]

set_option maxHeartbeats 200000000 in
theorem rotDigits_ok : rotDigitsPCs.all (clear [68] fused.id) = true := by
  decide +kernel

def preEntryPCs : List Nat := [0,2,5,10,15,17,19,20,23,26,28,29]

set_option maxHeartbeats 200000000 in
theorem preEntry_ok : preEntryPCs.all (clear [2,4] prefixed.id) = true := by
  decide +kernel

set_option maxHeartbeats 200000000 in
theorem preCell_ok : prePath.all (clear [4] prefixed.id) = true := by
  decide +kernel

def preCfgPCs : List Nat := [34,36,37,38,40,43,45,47,48,50,53,55,57,58,61,63,65,67,68,69,71,74,76,78,80,82,85,87]

set_option maxHeartbeats 200000000 in
theorem preCfg_ok : preCfgPCs.all (clear [37] prefixed.id) = true := by
  decide +kernel

def preDigitsPCs : List Nat := [50,53,55,57,58,61,63,65,67,68,69,71,74,76,78,80,82,85,87]

set_option maxHeartbeats 200000000 in
theorem preDigits_ok : preDigitsPCs.all (clear [48] prefixed.id) = true := by
  decide +kernel

def keyEntryPCs : List Nat := [0,2,4,7,11,14,16,18,20,22,24,26,28,30,32,34,36,37]

set_option maxHeartbeats 200000000 in
theorem keyEntry_ok : keyEntryPCs.all (clear [3,4] keyBatch.id) = true := by
  decide +kernel

set_option maxHeartbeats 200000000 in
theorem keyCell_ok : keyPath.all (clear [7] keyBatch.id) = true := by
  decide +kernel

def keyGatesPCs : List Nat := [2,4,7,11,14,16,18,20,22,24,26,28,30,32,34,36,37,40,44,46,47,49,53,55,57,59,63,66,69,70,71,73,77,80,82]

set_option maxHeartbeats 200000000 in
theorem keyGates_ok : keyGatesPCs.all (clear [8] keyBatch.id) = true := by
  decide +kernel

def keyDigitsPCs : List Nat := [49,53,55,57,59,63,66,69,70,71,73,77,80,82]

set_option maxHeartbeats 200000000 in
theorem keyDigits_ok : keyDigitsPCs.all (clear [47] keyBatch.id) = true := by
  decide +kernel

end Prelude

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
