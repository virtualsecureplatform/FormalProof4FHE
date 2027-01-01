module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopWiring

@[expose] public section
/-! Check values, addresses and saved data at every rotation preflight call. -/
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

def borrowAddress (ty d : Nat) (a : Addr) :=
  Addr.field (.field a (.adt ty none) d) (.adt 186 none) 0

def rotBase : List Nat := [4,11,57,68]
def rotFixed := 87 :: rotBase
def rotState := 94 :: rotFixed
def rotBody := 99 :: rotState

theorem fused_indexZero
    (input0 : mem (.localSlot 4) = .pointer a₀ none) :
    Wired fused.id 79 mem [.pointer (borrowAddress 45 5 a₀) none,.bits 0] rotBase := by
  rw [←overwrite input0]
  exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem fused_width
    (input0 : mem (.localSlot 89) = .pointer a₀ none) :
    Wired fused.id 81 mem [.pointer a₀ none] rotBase := by
  rw [←overwrite input0]
  exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem fused_init
    (input0 : mem (.localSlot 11) = .bits n) :
    Wired fused.id 83 mem [StdLib.range 0 n] rotFixed := by
  rw [←overwrite input0]
  exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem fused_next :
    Wired fused.id 85 mem [.pointer (.root (.localSlot 94)) none] rotState := by
  exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem fused_coeff
    (input0 : mem (.localSlot 4) = .pointer a₀ none)
    (input1 : mem (.localSlot 95) = .data 169 (some 1) [.bits n]) :
    Wired fused.id 88 mem [.pointer (.field a₀ (.adt 45 none) 1) none,.bits n] rotState := by
  rw [←overwrite input0,←overwrite input1]
  exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem fused_coLen
    (input0 : mem (.localSlot 103) = .pointer a₀ none) :
    Wired fused.id 90 mem [.pointer a₀ none] rotBody := by
  rw [←overwrite input0]
  exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem fused_final
    (input0 : mem (.localSlot 4) = .pointer a₀ none)
    (input1 : mem (.localSlot 99) = .bits n) :
    Wired fused.id 98 mem [.pointer (.field a₀ (.adt 45 none) 3) none,.bits n] rotBody := by
  rw [←overwrite input0,←overwrite input1]
  exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem fused_fiLen
    (input0 : mem (.localSlot 112) = .pointer a₀ none) :
    Wired fused.id 103 mem [.pointer a₀ none] rotBody := by
  rw [←overwrite input0]
  exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem fused_borrow
    (input0 : mem (.localSlot 4) = .pointer a₀ none)
    (input1 : mem (.localSlot 99) = .bits n) :
    Wired fused.id 114 mem [.pointer (borrowAddress 45 5 a₀) none,.bits n] rotBody := by
  rw [←overwrite input0,←overwrite input1]
  exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem fused_brLen
    (input0 : mem (.localSlot 120) = .pointer a₀ none) :
    Wired fused.id 119 mem [.pointer a₀ none] rotBody := by
  rw [←overwrite input0]
  exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem fused_current (proof : mem (.localSlot 4) = .pointer a₀ none)
    (index : mem (.localSlot 95) = .data 169 (some 1) [.bits n]) :
    taken fused.id 88 mem (.localSlot 99) = .bits n := by
  rw [←overwrite proof,←overwrite index]
  rfl

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
