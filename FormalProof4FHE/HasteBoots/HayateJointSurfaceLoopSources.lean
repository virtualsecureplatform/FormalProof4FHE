module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopInputs

@[expose] public section
/-! Pin the exact Rust declaration and destination of each of the ten preflight replies. -/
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

theorem fused_from_85 : Source fused.id fusedBack 86 85 95 158 :=
  ⟨rfl,by decide,rfl,rfl,rfl⟩

theorem fused_from_90 : Source fused.id fusedBack 93 90 101 86 :=
  ⟨rfl,by decide,rfl,rfl,rfl⟩

theorem fused_from_103 : Source fused.id fusedBack 107 103 110 87 :=
  ⟨rfl,by decide,rfl,rfl,rfl⟩

theorem fused_from_119 : Source fused.id fusedBack 122 119 118 86 :=
  ⟨rfl,by decide,rfl,rfl,rfl⟩

theorem keyBatch_from_94 : Source keyBatch.id keyBatchBack 95 94 101 158 :=
  ⟨rfl,by decide,rfl,rfl,rfl⟩

theorem keyBatch_from_129 : Source keyBatch.id keyBatchBack 133 129 129 86 :=
  ⟨rfl,by decide,rfl,rfl,rfl⟩

theorem keyBatch_from_144 : Source keyBatch.id keyBatchBack 149 144 137 86 :=
  ⟨rfl,by decide,rfl,rfl,rfl⟩

theorem prefixed_from_91 : Source prefixed.id prefixedBack 92 91 95 569 :=
  ⟨rfl,by decide,rfl,rfl,rfl⟩

theorem prefixed_from_96 : Source prefixed.id prefixedBack 97 96 103 570 :=
  ⟨rfl,by decide,rfl,rfl,rfl⟩

theorem prefixed_from_103 : Source prefixed.id prefixedBack 104 103 118 571 :=
  ⟨rfl,by decide,rfl,rfl,rfl⟩

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
