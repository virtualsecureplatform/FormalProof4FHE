module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopWalkIn

@[expose] public section
/-! Check all 116 blocks before the three batch scans against the extracted graph. -/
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

def rotPath : List Nat :=
  [0,2,5,10,14,17,19,21,22,24,25,27,28,30,31,33,34,35,36,39,42,
   44,45,47,50,52,53,54,56,59,61,63,64,66,69,71,73,74,77]

def rotPrior : Incoming
  | 2 => some 0
  | 5 => some 2
  | 10 => some 5
  | 14 => some 10
  | 17 => some 14
  | 19 => some 17
  | 21 => some 19
  | 22 => some 21
  | 24 => some 22
  | 25 => some 24
  | 27 => some 25
  | 28 => some 27
  | 30 => some 28
  | 31 => some 30
  | 33 => some 31
  | 34 => some 33
  | 35 => some 34
  | 36 => some 35
  | 39 => some 36
  | 42 => some 39
  | 44 => some 42
  | 45 => some 44
  | 47 => some 45
  | 50 => some 47
  | 52 => some 50
  | 53 => some 52
  | 54 => some 53
  | 56 => some 54
  | 59 => some 56
  | 61 => some 59
  | 63 => some 61
  | 64 => some 63
  | 66 => some 64
  | 69 => some 66
  | 71 => some 69
  | 73 => some 71
  | 74 => some 73
  | 77 => some 74
  | 79 => some 77
  | _ => none

set_option maxHeartbeats 130000000 in
theorem rotPath_ok :
    certified fused.id rotPrior = true ∧ links rotPrior rotPath.reverse 79 = true := by
  decide +kernel

theorem rotPath_walk
    (run : Execution (handler lib fuel depth) lib.cleanup fused.id post y (some 0) mem x ps)
    (seen : At fused.id ps 79 n after) : Walk lib fused.id rotPath mem after := by
  simpa only [List.reverse_reverse] using
    backward rotPath_ok.1 (by decide) rotPath_ok.2 run seen

def prePath : List Nat :=
  [0,2,5,10,15,17,19,20,23,26,28,29,31,34,36,37,38,40,43,45,47,
   48,50,53,55,57,58,61,63,65,67,68,69,71,74,76,78,80,82,85,87]

def prePrior : Incoming
  | 2 => some 0
  | 5 => some 2
  | 10 => some 5
  | 15 => some 10
  | 17 => some 15
  | 19 => some 17
  | 20 => some 19
  | 23 => some 20
  | 26 => some 23
  | 28 => some 26
  | 29 => some 28
  | 31 => some 29
  | 34 => some 31
  | 36 => some 34
  | 37 => some 36
  | 38 => some 37
  | 40 => some 38
  | 43 => some 40
  | 45 => some 43
  | 47 => some 45
  | 48 => some 47
  | 50 => some 48
  | 53 => some 50
  | 55 => some 53
  | 57 => some 55
  | 58 => some 57
  | 61 => some 58
  | 63 => some 61
  | 65 => some 63
  | 67 => some 65
  | 68 => some 67
  | 69 => some 68
  | 71 => some 69
  | 74 => some 71
  | 76 => some 74
  | 78 => some 76
  | 80 => some 78
  | 82 => some 80
  | 85 => some 82
  | 87 => some 85
  | 89 => some 87
  | _ => none

set_option maxHeartbeats 130000000 in
theorem prePath_ok :
    certified prefixed.id prePrior = true ∧ links prePrior prePath.reverse 89 = true := by
  decide +kernel

theorem prePath_walk
    (run : Execution (handler lib fuel depth) lib.cleanup prefixed.id post y (some 0) mem x ps)
    (seen : At prefixed.id ps 89 n after) : Walk lib prefixed.id prePath mem after := by
  simpa only [List.reverse_reverse] using
    backward prePath_ok.1 (by decide) prePath_ok.2 run seen

def keyPath : List Nat :=
  [0,2,4,7,11,14,16,18,20,22,24,26,28,30,32,34,36,37,40,44,46,
   47,49,53,55,57,59,63,66,69,70,71,73,77,80,82]

def keyPrior : Incoming
  | 2 => some 0
  | 4 => some 2
  | 7 => some 4
  | 11 => some 7
  | 14 => some 11
  | 16 => some 14
  | 18 => some 16
  | 20 => some 18
  | 22 => some 20
  | 24 => some 22
  | 26 => some 24
  | 28 => some 26
  | 30 => some 28
  | 32 => some 30
  | 34 => some 32
  | 36 => some 34
  | 37 => some 36
  | 40 => some 37
  | 44 => some 40
  | 46 => some 44
  | 47 => some 46
  | 49 => some 47
  | 53 => some 49
  | 55 => some 53
  | 57 => some 55
  | 59 => some 57
  | 63 => some 59
  | 66 => some 63
  | 69 => some 66
  | 70 => some 69
  | 71 => some 70
  | 73 => some 71
  | 77 => some 73
  | 80 => some 77
  | 82 => some 80
  | 84 => some 82
  | _ => none

set_option maxHeartbeats 130000000 in
theorem keyPath_ok :
    certified keyBatch.id keyPrior = true ∧ links keyPrior keyPath.reverse 84 = true := by
  decide +kernel

theorem keyPath_walk
    (run : Execution (handler lib fuel depth) lib.cleanup keyBatch.id post y (some 0) mem x ps)
    (seen : At keyBatch.id ps 84 n after) : Walk lib keyBatch.id keyPath mem after := by
  simpa only [List.reverse_reverse] using
    backward keyPath_ok.1 (by decide) keyPath_ok.2 run seen

end Prelude

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
