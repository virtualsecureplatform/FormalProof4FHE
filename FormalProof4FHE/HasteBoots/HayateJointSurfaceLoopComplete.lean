module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopDeclared

@[expose] public section
/-! A single preflight router implements both required import contracts. -/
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

namespace Middle
open HayateRustUllbcHeap renaming Address → Addr
open Wiring.Scratch (middle receiver writesOnly Protected)
open StdLib (iterator)

open Erasure (Base Annotation instrument)
open Logged (Method Router)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop : Base T}

/-- The private preflight uses nested dispatch. The other 21 sites
use fixed methods in addition to the 29 row and length operations. -/
def install (table : Router α T) : Router α T where
  cleanup := table.cleanup
  payload := table.payload
  select i j x mem req :=
    if middle i j then StdLib.method x (Middle.evaluate table.cleanup i j mem req)
    else (StdLib.install table).select i j x mem req

theorem installed (table : Router α T) : StdLib.Installed (install table) := by
  intro i j fn x mem req pc decl
  have miss : middle i j ≠ true := by
    intro h
    rw [disjoint h] at pc
    contradiction
  simp only [install,ite_eq_right miss]
  exact StdLib.installed table _ _ _ _ _ _ pc decl

theorem silent {result : Option Reply} (ok : table.Handles obj setup w device)
    (call : device.foreign i j start mem req = some (ans,stop))
    (method : table.select i j start mem req = StdLib.method start result) :
    result = some ans ∧ stop = start ∧ table.note obj setup w i j start mem req ans stop =
      .ordinary [] [] := by
  obtain ⟨tag,response⟩ := ok.response _ _ _ _ _ _ _ call
  simp only [Router.note,Method.run_iff.mpr response]
  rw [method] at response
  cases result with
  | none => cases response
  | some r =>
    obtain ⟨eq,state,note⟩ := response.unique Method.pure
    exact ⟨congrArg some eq.symm,state,note⟩

theorem fixed (std : StdLib.Installed table) (ok : table.Handles obj setup w device)
    (call : device.foreign i j start mem req = some (ans,stop))
    (pc : StdLib.site i j = some d) (decl : req.func = .direct d) :
    StdLib.apply d mem req.values = some ans ∧ stop = start ∧
    table.note obj setup w i j start mem req ans stop = .ordinary [] [] :=
  silent ok call (std _ _ _ _ _ _ pc decl)

theorem intervening (ok : (install table).Handles obj setup w device)
    (call : device.foreign i j start mem req = some (ans,stop))
    (pc : middle i j = true) :
    Middle.evaluate table.cleanup i j mem req = some ans ∧ stop = start ∧
    (install table).note obj setup w i j start mem req ans stop = .ordinary [] [] :=
  silent ok call (by simp only [install,pc,ite_true])

theorem protects (ok : (install table).Handles obj setup w device) : Protected device := by
  intro i j x mem req ans y hit called
  exact evaluate_safe (intervening ok called hit).1

theorem imports (table : Router α T) :
    StdLib.Realizes ((install table).imports obj setup w) ∧
    Protected ((install table).imports obj setup w) :=
  ⟨(installed table).realizes (install table).handles,protects (install table).handles⟩

end Middle

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
