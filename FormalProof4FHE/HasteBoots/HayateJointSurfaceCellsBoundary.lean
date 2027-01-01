module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceCellsControl

@[expose] public section
/-! Apply the static import laws to the device and its passive observer. -/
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
namespace Cells
open HayateRustUllbcRelocate (value push)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcEffects (Path)
open HayateRustUllbcWriteback (Updates)
variable {loans : List Path} {decl : Nat} {ev : Receipt}

open Loop Loop.Wiring Loop.Wiring.Prelude
open Erasure (Base Annotation instrument Note)
open Logged (Router Script)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop : Base T}
    {radix : Radix} {other : Other} {actions : Parents.ParentMethods T}
    {mode : Logged.Method α T} {tagged : Note α}

theorem Controlled.imported (safe : Controlled table) (clean : Cleanup table.cleanup)
    (ok : table.Handles obj setup w device) : Boundary device := by
  refine ⟨?_,by rw [ok.cleanup];exact clean⟩
  intro i j x mem req ans y run
  obtain ⟨tag,hit⟩ := ok.response _ _ _ _ _ _ _ run
  obtain ⟨legal,fixed⟩ := safe _ _ _ _ _ _ _ _ _ _ _ hit
  exact ⟨legal,fun hidden => (fixed hidden).1⟩

theorem after_silent (s : Erasure.State α T) :
    Erasure.after s (Erasure.project s) (.ordinary [] []) = s := by
  simp only [Erasure.after,Erasure.decorate,Erasure.project,Note.update,Erasure.Tape.issue,
    CallLog.issue,List.append_nil]

theorem Controlled.instrumented (safe : Controlled table) (clean : Cleanup table.cleanup)
    (ok : table.Handles obj setup w device) :
    Boundary (instrument device (table.note obj setup w)) := by
  refine ⟨?_,(safe.imported clean ok).cleanup⟩
  intro i j x mem req ans y run
  obtain ⟨⟨answer,last⟩,returned,eq⟩ := Option.map_eq_some_iff.mp run
  cases eq
  obtain ⟨tag,hit⟩ := ok.response _ _ _ _ _ _ _ returned
  obtain ⟨legal,stable⟩ := safe _ _ _ _ _ _ _ _ _ _ _ hit
  refine ⟨legal,?_⟩
  intro hidden
  obtain ⟨rfl,rfl⟩ := stable hidden
  simp only [Router.note,Logged.Method.run_iff.mpr hit,after_silent]

theorem complete (safe : Controlled table) (localOps : LocalControl α actions)
    (ok : (Parents.scans radix other (Parents.withParents actions table)).Handles obj setup w device) :
    Boundary (instrument device
      ((Parents.scans radix other (Parents.withParents actions table)).note obj setup w)) :=
  (safe.installed localOps radix other).instrumented discards ok

end Cells
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
