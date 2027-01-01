module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopLibrary

@[expose] public section
/-! Derive the iterator, vector length and scan replies from the operands of the import. -/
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
open HayateRustCalls (Value)
open HayateRustUllbcHeap renaming Address → Addr

def InRange (mem : Heap) (args : List Datum) (j n : Nat) :=
  ∃ a : Addr, args = [.pointer a none] ∧ a.load mem = some (range j n)

def Vector (mem : Heap) (args : List Datum) (n : Nat) :=
  ∃ (a : Addr) (rows : List Datum), args = [.pointer a none] ∧
    a.load mem = some (.vector rows) ∧ rows.length = n

def sizes (data : Value α) := (List.range data.len).map fun j => (data.get j).len

/-- Contents of the slice and the captured configuration field, before
calling the actual predicate. -/
def Captured (mem : Heap) (args : List Datum) (fn : Nat) (data : Value α) (w : Nat) :=
  ∃ (it a cap : Addr) (tag : Nat) (rows : List Datum),
    args = [.pointer it none,.data tag none [.pointer cap none]] ∧ tag + 181 = fn ∧
    it.load mem = some (iterator a data.len 0) ∧
    (Addr.slice a data.len).load mem = some (.array rows) ∧
    rows.mapM vectorSize = some (sizes data) ∧ bound mem cap fn = some w

variable {fn w : Nat} {data : Value α}

theorem InRange.option (args : InRange mem xs j n) (ok : advance mem xs = some ans)
    (atSlot : after (.localSlot d) = ans.value) : Iteration after d j n := by
  obtain ⟨a,rfl,seen⟩ := args
  simp only [advance,seen,range,Option.bind_eq_bind,Option.bind_some,pure,Option.some.injEq] at ok
  subst ans
  by_cases h : j < n
  · exact ⟨169,[.bits j],by simpa [h,next] using atSlot⟩
  exact ⟨169,[],by simpa [h,next] using atSlot⟩

theorem Vector.word (args : Vector mem xs n) (ok : length mem xs = some ans)
    (atSlot : after (.localSlot d) = ans.value) : Word after d n := by
  obtain ⟨a,rows,rfl,seen,rfl⟩ := args
  simp only [length,HayateRustUllbcEval.vectorLen,Datum.target,Option.bind_eq_bind,
    Option.bind_some,seen] at ok
  split at ok
  · rename_i lt
    cases ok
    exact ⟨atSlot,lt⟩
  contradiction

theorem Captured.boolean (args : Captured mem xs fn data w)
    (ok : inspect fn mem xs = some ans) :
    ans.value = .bits (mismatch data w) := by
  obtain ⟨it,a,cap,tag,rows,rfl,rfl,h,seen,widths,sz⟩ := args
  simp only [inspect,ne_eq,not_true_eq_false,ite_false,h,iterator,Option.bind_eq_bind,
    Option.bind_some,seen,widths,sz,pure,Option.some.injEq] at ok
  subst ans
  simp only [checkedRows,sizes,mismatch,List.any_map,Function.comp_def]

end StdLib

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
