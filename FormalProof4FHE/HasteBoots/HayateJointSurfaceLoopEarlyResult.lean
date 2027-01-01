module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopEarlySlots

@[expose] public section
/-! Execute both successful map_err calls, all five Result branches and the payload moves. -/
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

theorem Transition.rotControl (step : Transition lib fused.id 52 mem after)
    (arg : mem (.localSlot 62) = okValue 124 (decomp n u)) :
    after (.localSlot 61) = okValue 123 (decomp n u) := by
  apply step.observed
  intro x fuel depth
  rw [←overwrite arg]
  rfl

theorem Transition.rotMove (step : Transition lib fused.id 54 mem after)
    (arg : mem (.localSlot 61) = okValue 123 (decomp n u)) :
    after (.localSlot 60) = decomp n u := by
  apply step.observed
  intro x fuel depth
  rw [←overwrite arg]
  rfl

theorem Transition.rotMapped (step : Transition lib fused.id 59 mem after)
    (arg : mem (.localSlot 71) = okValue 127 (.bits 8)) :
    after (.localSlot 70) = okValue 126 (.bits 8) := by
  apply step.observed
  intro x fuel depth
  rw [←overwrite arg]
  rfl

theorem Transition.rotBranch (step : Transition lib fused.id 61 mem after)
    (arg : mem (.localSlot 70) = okValue 126 (.bits 8)) :
    after (.localSlot 69) = okValue 125 (.bits 8) := by
  apply step.observed
  intro x fuel depth
  rw [←overwrite arg]
  rfl

theorem Transition.rotRead (step : Transition lib fused.id 64 mem after)
    (arg : mem (.localSlot 69) = okValue 125 (.bits 8)) :
    after (.localSlot 68) = .bits 8 := by
  apply step.observed
  intro x fuel depth
  rw [←overwrite arg]
  rfl

theorem Transition.preControl (step : Transition lib prefixed.id 36 mem after)
    (arg : mem (.localSlot 42) = okValue 124 (decomp n u)) :
    after (.localSlot 41) = okValue 123 (decomp n u) := by
  apply step.observed
  intro x fuel depth
  rw [←overwrite arg]
  rfl

theorem Transition.preMove (step : Transition lib prefixed.id 38 mem after)
    (arg : mem (.localSlot 41) = okValue 123 (decomp n u)) :
    after (.localSlot 40) = decomp n u := by
  apply step.observed
  intro x fuel depth
  rw [←overwrite arg]
  rfl

theorem Transition.preMapped (step : Transition lib prefixed.id 43 mem after)
    (arg : mem (.localSlot 51) = okValue 127 (.bits 8)) :
    after (.localSlot 50) = okValue 126 (.bits 8) := by
  apply step.observed
  intro x fuel depth
  rw [←overwrite arg]
  rfl

theorem Transition.preBranch (step : Transition lib prefixed.id 45 mem after)
    (arg : mem (.localSlot 50) = okValue 126 (.bits 8)) :
    after (.localSlot 49) = okValue 125 (.bits 8) := by
  apply step.observed
  intro x fuel depth
  rw [←overwrite arg]
  rfl

theorem Transition.preRead (step : Transition lib prefixed.id 48 mem after)
    (arg : mem (.localSlot 49) = okValue 125 (.bits 8)) :
    after (.localSlot 48) = .bits 8 := by
  apply step.observed
  intro x fuel depth
  rw [←overwrite arg]
  rfl

theorem Transition.keyBranch (step : Transition lib keyBatch.id 44 mem after)
    (arg : mem (.localSlot 49) = okValue 587 (.bits 13)) :
    after (.localSlot 48) = okValue 586 (.bits 13) := by
  apply step.observed
  intro x fuel depth
  rw [←overwrite arg]
  rfl

theorem Transition.keyRead (step : Transition lib keyBatch.id 47 mem after)
    (arg : mem (.localSlot 48) = okValue 586 (.bits 13)) :
    after (.localSlot 47) = .bits 13 := by
  apply step.observed
  intro x fuel depth
  rw [←overwrite arg]
  rfl

end Prelude

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
