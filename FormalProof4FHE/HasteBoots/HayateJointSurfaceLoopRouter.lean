module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopLive

@[expose] public section
/-! Install the projected preflight methods in the adaptive reader table and transport them through instrumentation. -/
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
open Erasure (Base Annotation instrument)
open Logged (Method Router)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T}

def method (x : Base T) : Option Reply → Method α T
  | some r => .script (.done (r,x.2))
  | none => .reject

/-- These fixed methods never read the oracle, alter the cursor or
inspect a future proof. The remaining sites keep their original table. -/
def install (table : Router α T) : Router α T where
  payload := table.payload
  cleanup := table.cleanup
  select i j x mem req :=
    match site i j with
    | some fn =>
      match req.func with
      | .direct f => if f = fn then method x (apply f mem req.values) else .reject
      | _ => .reject
    | none => table.select i j x mem req

def Installed (table : Router α T) :=
  ∀ i j fn x mem (req : Request), site i j = some fn → req.func = .direct fn →
    table.select i j x mem req = method x (apply fn mem req.values)

theorem installed (table : Router α T) : Installed (install table) := by
  intro i j fn x mem req pc decl
  simp only [install,pc,decl,ite_true]

theorem Installed.realizes (std : Installed table)
    (ok : table.Handles obj setup w device) : Realizes device := by
  intro i j fn x mem req ans y pc decl called
  obtain ⟨tag,response⟩ := ok.response _ _ _ _ _ _ _ called
  rw [std _ _ _ _ _ _ pc decl] at response
  cases v : apply fn mem req.values with
  | none =>
    rw [v,method] at response
    cases response
  | some r =>
    rw [v,method] at response
    exact congrArg some (Method.pure.unique response).1

theorem Realizes.instrumented (std : Realizes device) (note : Annotation α T) :
    Realizes (instrument device note) := by
  intro i j fn x mem req ans y pc decl called
  obtain ⟨⟨r,t⟩,h,eq⟩ := Option.map_eq_some_iff.mp called
  cases eq
  exact std _ _ _ _ _ _ _ _ pc decl h

theorem installed_imports (table : Router α T) :
    Realizes ((install table).imports obj setup w) :=
  (installed table).realizes (install table).handles

end StdLib

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
