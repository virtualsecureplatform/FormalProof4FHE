module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsNew

@[expose] public section
/-! Install checked parent methods, vector operations and fresh boxes. -/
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
namespace Parents
open Loop Loop.Wiring Loop.Wiring.Prelude
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcRelocate (value push)
variable {m₀ m₁ m₂ m₃ : Heap} {a₀ a₁ : Addr} {ev : Receipt} {P : Nat → Heap → Prop}
    {keep : List Nat} {pcs : List Nat}
open HayateRustUllbcEffects (base store_away)
open Scratch (unchanged take_kept writable operation direct prepared_kept write_kept)
variable {fn : Target} {scope : Nat → Bool} {pre : List Nat}
variable {a₂ a₃ : Addr} {ℓ : Nat} {packet : Datum}
open HayateRustUllbcRelocate renaming address → migrate
variable {back : Incoming} {dst srcPC : Nat} {zone : Nat → Bool}
variable {outerTy ptrTy idx len target : Nat} {extra fields : List Datum}
open HayateRustUllbcEffects (Path)
open HayateRustUllbcWriteback (Updates)
variable {loans : List Path} {loan : Path}
variable {rows views : List Datum} {decl : Nat}

open Erasure (Base Annotation instrument)
open Logged (Router)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop : Base T}
variable {radix : Radix} {other : Other}
open Logged (Script)
open HayateFlow (Cursor)
open HayateRustTokens (Token)
open Wire (Bytes)
variable {state : T} {cur endCur : Cursor} {tokens : List Token} {chunks : List Bytes}
    {tagged : Erasure.Note α}
variable {actions : ParentMethods T}

def allocateBox (j : Nat) (mem : Heap) :=
  if j = 454 then freshBox mem 414 428 415 430 431
  else freshBox mem 416 433 417 435 436

def discard : Dispose := fun _ _ _ => some []

theorem discard_safe : DropSafe discard := by
  intro id mem v cs ok
  cases ok
  exact no_writes mem [v]

theorem discard_local : LocalDrops discard := by
  intro id mem v cs hit ok
  cases ok
  rfl

/-- The monitored bodies make their transcript calls through local
scripts. The projected PCS itself is reached in a private callee and
keeps the caller's supplied method table. -/
def withParents (actions : ParentMethods T) (table : Router α T) : Router α T where
  payload := table.payload
  cleanup := discard
  select i j start mem req :=
    if allocating i j then StdLib.method start (allocateBox j mem) else
    match sliceFn i j with
    | some decl => StdLib.method start (sliceMethod decl mem req.values)
    | none =>
      if monitored i then localMethod actions i j start mem req
      else table.select i j start mem req

theorem slice_place (pc : sliceFn i j = some decl) : allocating i j = false := by
  unfold sliceFn at pc
  split at pc <;> first | contradiction | rfl

theorem mapped_pure (ok : accumulatorSlices mem xs = some ans) : ans.changes = [] := by
  unfold accumulatorSlices at ok
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  rfl

theorem slice_readonly (ok : sliceMethod decl mem xs = some ans) : ans.changes = [] := by
  unfold sliceMethod at ok
  split at ok
  · exact mapped_pure ok
  exact slice_pure ok

theorem slice_import (ok : (withParents actions table).Handles obj setup w device)
    (pc : sliceFn i j = some decl)
    (run : device.foreign i j start mem req = some (ans,stop)) :
    sliceMethod decl mem req.values = some ans := by
  refine (Middle.silent ok run ?_).1
  simp only [withParents,slice_place pc,Bool.false_eq_true,ite_false,pc]

theorem box_import (ok : (withParents actions table).Handles obj setup w device)
    (active : allocating i j = true)
    (run : device.foreign i j start mem req = some (ans,stop)) :
    allocateBox j mem = some ans := by
  refine (Middle.silent ok run ?_).1
  simp only [withParents,active,ite_true]

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
