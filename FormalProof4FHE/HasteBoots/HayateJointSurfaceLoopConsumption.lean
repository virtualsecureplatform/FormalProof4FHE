module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopAccess

@[expose] public section
/-! Follow the actual condition moves through a branch, preserving the unconsumed heap. -/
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

/-- Identify the move used by the condition in a branch. The value can
determine the successor but does not affect which slot is consumed. -/
def consumes : End → Option Nat
  | .bool (.move (.slot d _)) .. | .switchInt (.move (.slot d _)) .. => some d
  | _ => none

theorem readBits_slot {ty k : Nat}
    (ok : readBits mem (.move (.slot d ty)) = some (k,after)) :
    after = replace mem (.localSlot d) .vacant := by
  rw [readBits,take] at ok
  obtain ⟨⟨_,_⟩,got,ret⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,mv⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨_,write,eq⟩ := Option.bind_eq_some_iff.mp mv
  obtain ⟨_,_,endp⟩ := Option.bind_eq_some_iff.mp ret
  cases eq
  cases endp
  exact (Option.some.inj (show some (replace mem (.localSlot d) .vacant) = some _ from write)).symm

theorem leave_slot (ok : leave cleanup false mem exit = some (pc,after))
    (slot : consumes exit = some d) : quiet exit = true ∧
      after = replace mem (.localSlot d) .vacant := by
  unfold consumes at slot
  split at slot
  · cases slot
    rw [leave] at ok
    obtain ⟨⟨k,_⟩,moved,endp⟩ := Option.bind_eq_some_iff.mp ok
    rcases k with _ | _ | k
    · cases endp
      exact ⟨rfl,readBits_slot moved⟩
    · cases endp
      exact ⟨rfl,readBits_slot moved⟩
    contradiction
  · cases slot
    rw [leave] at ok
    obtain ⟨⟨k,_⟩,moved,endp⟩ := Option.bind_eq_some_iff.mp ok
    cases endp
    exact ⟨rfl,readBits_slot moved⟩
  contradiction

def branch (i j : Nat) (mem : Heap) : Option Heap := do
  let b ← source i j
  let d ← consumes b.exit
  return replace (← localSteps b.body mem) (.localSlot d) .vacant

theorem Transfer.branch_eq (tr : Transfer i j dst mem after) (d : Nat)
    (ok : (source i j).bind (fun b => consumes b.exit) = some d) :
    branch i j mem = some after := by
  obtain ⟨S,lib,child,p,_,pass,rfl,_,rfl,rfl⟩ := tr
  rw [pass.hit,Option.bind_some] at ok
  obtain ⟨silent,eq⟩ := leave_slot pass.leaves ok
  rw [eq,quiet_frame pass.called silent]
  simp only [branch,pass.hit,Option.bind_eq_bind,Option.bind_some,ok,pass.localRun]
  rfl

def left (i j : Nat) (mem : Heap) := (branch i j mem).getD mem

theorem Transfer.keeps (tr : Transfer i j dst mem after) (d : Nat)
    (ok : (source i j).bind (fun b => consumes b.exit) = some d)
    (kept : Kept keep mem (left i j mem)) : Kept keep mem after := by
  rwa [left,tr.branch_eq d ok,Option.getD_some] at kept

theorem Kept.forget {other : List Nat} (h : Kept keep mem after) (bound : other ⊆ keep)
    (v : Datum) (diff : d ∉ other) :
    Kept other mem (replace after (.localSlot d) v) :=
  (h.thin bound).write v diff

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
