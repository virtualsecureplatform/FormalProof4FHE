module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopFirstBlocks

@[expose] public section
/-! Trace the locals preserved by private, Result and read-only library calls. -/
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

open Scratch (direct allowed writable operation prepared_kept write_kept locals_kept take_kept)

/-- Direct rotation, the key-switch coefficient loan and the two size
calls inside the input binder. Each call has shared inputs. -/
def singleReads : Nat → List Nat
  | 5 => [33,36,42,65]
  | 19 => [28]
  | 58 => [8,17]
  | _ => []

def early (i j : Nat) :=
  match i with
  | 6 => rotPath.contains j
  | 7 => prePath.contains j
  | 20 => keyPath.contains j
  | _ => (singleReads i).contains j

def ReadOnly (lib : Imports S) :=
  ∀ i j x mem req ans y, early i j = true →
    lib.foreign i j x mem req = some (ans,y) → ans.changes = []

def readOnlyCall (i j : Nat) (fn : Target) :=
  match route i j fn with
  | some k => (paths k).isEmpty
  | none => (Results.lookup fn).isSome || early i j

theorem clean_call (safe : ReadOnly lib) (check : readOnlyCall i j inv.func = true)
    (call : InvocationAt (handler lib fuel depth) i j x mem inv req current ans updated after y) :
    updated = current := by
  suffices no : ans.changes = [] by
    have writes := call.changed
    rw [no] at writes
    exact (Option.some.inj (show some current = some updated from writes)).symm
  have target := resolved i j call.prepared
  have actual := call.called
  have same := (HayateRustUllbcCall.prepared call.prepared).1
  rw [handler,dispatch,target,same] at actual
  unfold readOnlyCall at check
  cases loc : route i j inv.func with
  | some k =>
    rw [loc] at check actual
    have zero : paths k = [] := List.isEmpty_iff.mp check
    cases depth with
    | zero => contradiction
    | succ d =>
      obtain ⟨post,frame⟩ := child_iff.mp actual
      exact no_changes frame.returned zero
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
      rfl

def leavesSafe (keep : List Nat) (i j : Nat) : End → Bool
  | .call inv .. => direct inv.func && inv.args.all (allowed keep) && writable keep inv.dest &&
    readOnlyCall i j inv.func
  | .check test .. => allowed keep test
  | e => Scratch.finish keep i j e

theorem safe_leave (safety : ReadOnly lib) (check : leavesSafe keep i j exit = true)
    (obs : Observed (handler lib fuel depth) i j x mem exit current y event)
    (ok : leave lib.cleanup false current exit = some (pc,after)) :
    Kept keep mem after := by
  cases obs with
  | localOnly _ no =>
    cases exit with
    | call => contradiction
    | check =>
      obtain ⟨_,_,_,got⟩ := HayateRustUllbcExit.bits (HayateRustUllbcExit.asserted ok).2
      exact take_kept got check
    | _ => exact Scratch.local_leave (i := i) (j := j) no check ok
  | invoked _ _ _ seen =>
    cases ok
    simp only [leavesSafe,Bool.and_eq_true] at check
    obtain ⟨⟨⟨direct,moved⟩,localOnly⟩,call⟩ := check
    have placed := seen.placed
    rw [clean_call safety call seen] at placed
    exact (prepared_kept seen.prepared direct moved).trans (write_kept placed localOnly)

def clear (keep : List Nat) (i j : Nat) :=
  (source i j).any fun b => b.body.all (operation keep) && leavesSafe keep i j b.exit

theorem Transition.kept (step : Transition lib i j mem after) (safe : ReadOnly lib)
    (check : clear keep i j = true) : Kept keep mem after := by
  obtain ⟨p,fuel,depth,valid,rfl,rfl,rfl⟩ := step
  simp only [clear,valid.hit,Option.any_some,Bool.and_eq_true] at check
  exact (locals_kept valid.localRun check.1).trans
    (safe_leave safe check.2 valid.called valid.leaves)

theorem Walk.kept (walk : Walk lib i pcs mem after) (safe : ReadOnly lib)
    (check : pcs.all (clear keep i) = true) : Kept keep mem after := by
  induction walk with
  | nil => exact unchanged ..
  | cons first _ ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp check
    exact (first.kept safe head).trans (ih tail)

end Prelude

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
