module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopLocals

@[expose] public section
/-! Bound changes by the actual mutable paths, interpreter cases and two local iterator destinations. -/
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

namespace Scratch
open HayateRustUllbc (Operand)
variable {ty : Nat}

/-- Additional inspections between the measured row checks. The two
slice adapters can write their private iterator. The remaining host
calls in these spans may not change the caller's memory. -/
def middle : Nat → Nat → Bool
  | 6,126 | 6,130 | 6,132 => true
  | 20,97 | 20,99 | 20,101 | 20,103 | 20,106 =>
    true
  | 20,153 | 20,155 | 20,160 | 20,163 | 20,167 | 20,170 =>
    true
  | 20,179 | 20,182 | 20,189 | 20,195 | 20,196 | 20,198 | 20,199 | 20,202 =>
    true
  | _,_ => false

def receiver : Nat → Nat → Option Nat
  | 20,170 => some 152
  | 20,189 => some 169
  | _,_ => none

def writesOnly (i j : Nat) (mem : Heap) (args : List Datum) (cs : List Change) :=
  ∀ c ∈ cs, ∃ d, receiver i j = some d ∧
    destination mem args c = some (.root (.localSlot d))

def Protected (lib : Imports S) :=
  ∀ i j x mem req ans y, middle i j = true →
    lib.foreign i j x mem req = some (ans,y) → writesOnly i j mem req.values ans.changes

def clearOf (keep : List Nat) (i j : Nat) :=
  match receiver i j with
  | some d => !(keep.contains d)
  | none => true

theorem unchanged_io (args : List Datum) : writesOnly i j mem args [] :=
  fun c h => by contradiction

theorem effects_kept (none : clearOf keep i j = true) (safe : writesOnly i j mem xs cs)
    (ok : cs.foldlM (HayateRustUllbcEffects.apply mem xs) m₀ = some after) :
    Kept keep m₀ after := by
  induction cs generalizing m₀ with
  | nil => cases ok;exact unchanged ..
  | cons c cs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid,first,tail⟩ := Option.bind_eq_some_iff.mp ok
    have rest := ih (fun c h => safe c (List.mem_cons_of_mem _ h)) tail
    obtain ⟨addr,loc,update⟩ := changed first
    obtain ⟨d,recv,atRoot⟩ := safe c List.mem_cons_self
    rw [loc] at atRoot
    cases atRoot
    have eq : some (replace m₀ (.localSlot d) (writes c)) = some mid := update
    cases eq
    have away : d ∉ keep := by simpa [clearOf,recv] using none
    exact ((unchanged keep m₀).write _ away).trans rest

/-- The local write set of a private function follows from its actual
mutable paths. Built-in Result handling never writes through a loan. -/
def safeCall (i j : Nat) (fn : Target) :=
  match route i j fn,Results.lookup fn with
  | some k,_ => (paths k).isEmpty
  | none,some _ => true
  | none,none => middle i j

theorem writes_safe (safe : Protected lib) (check : safeCall i j inv.func = true)
    (call : InvocationAt (handler lib fuel depth) i j x mem inv req current ans updated after y) :
    writesOnly i j current req.values ans.changes := by
  have target := resolved i j call.prepared
  have actual := call.called
  have same := (HayateRustUllbcCall.prepared call.prepared).1
  rw [handler,dispatch,target,same] at actual
  unfold safeCall at check
  cases loc : route i j inv.func with
  | some k =>
    rw [loc] at check actual
    have zero : paths k = [] := List.isEmpty_iff.mp check
    cases depth with
    | zero => contradiction
    | succ d =>
      obtain ⟨post,frame⟩ := child_iff.mp actual
      rw [no_changes frame.returned zero]
      exact unchanged_io _
  | none =>
    rw [loc] at check actual
    cases result : Results.lookup inv.func with
    | none =>
      rw [result] at check actual
      exact safe _ _ _ _ _ _ _ check actual
    | some pair =>
      obtain ⟨id,op⟩ := pair
      rw [result] at actual
      obtain ⟨v,_,eq⟩ := Option.map_eq_some_iff.mp actual
      cases eq
      exact unchanged_io _

end Scratch

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
