module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopRotation

@[expose] public section
/-! Check every argument and preserved input in the key-switch range and length calls. -/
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

def keyBase : List Nat := [7,8,47]
def keyFixed := 93 :: keyBase
def keyState := 100 :: keyFixed
def keyBody := 105 :: keyState

theorem keyBatch_indexZero
    (input0 : mem (.localSlot 7) = .pointer a₀ none) :
    Wired keyBatch.id 84 mem [.pointer (borrowAddress 189 3 a₀) none,.bits 0] keyBase := by
  rw [←overwrite input0]
  exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem keyBatch_width
    (input0 : mem (.localSlot 95) = .pointer a₀ none) :
    Wired keyBatch.id 88 mem [.pointer a₀ none] keyBase := by
  rw [←overwrite input0]
  exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem keyBatch_init
    (input0 : mem (.localSlot 8) = .bits n) :
    Wired keyBatch.id 91 mem [StdLib.range 0 n] keyFixed := by
  rw [←overwrite input0]
  exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem keyBatch_next :
    Wired keyBatch.id 94 mem [.pointer (.root (.localSlot 100)) none] keyState := by
  exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem keyBatch_coeff
    (input0 : mem (.localSlot 7) = .pointer a₀ none)
    (input1 : mem (.localSlot 105) = .bits n) :
    Wired keyBatch.id 124 mem [.pointer (.field a₀ (.adt 189 none) 0) none,.bits n] keyBody := by
  rw [←overwrite input0,←overwrite input1]
  exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem keyBatch_coLen
    (input0 : mem (.localSlot 131) = .pointer a₀ none) :
    Wired keyBatch.id 129 mem [.pointer a₀ none] keyBody := by
  rw [←overwrite input0]
  exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem keyBatch_borrow
    (input0 : mem (.localSlot 7) = .pointer a₀ none)
    (input1 : mem (.localSlot 105) = .bits n) :
    Wired keyBatch.id 139 mem [.pointer (borrowAddress 189 3 a₀) none,.bits n] keyBody := by
  rw [←overwrite input0,←overwrite input1]
  exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem keyBatch_brLen
    (input0 : mem (.localSlot 139) = .pointer a₀ none) :
    Wired keyBatch.id 144 mem [.pointer a₀ none] keyBody := by
  rw [←overwrite input0]
  exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
