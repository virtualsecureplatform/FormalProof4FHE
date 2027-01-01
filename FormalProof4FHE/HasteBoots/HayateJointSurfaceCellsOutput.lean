module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceCellsBoundary

@[expose] public section
/-! Typed outcomes for adaptive import scripts, with identical parent and general responses. -/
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

/-- The result of a single Rust method. Monitored parent calls also
respect the caller-specific footprint used for packet provenance. -/
structure Output (i j : Nat) (mem : Heap) (req : Request) where
  answer : Reply
  safe : Admissible mem req.values answer.changes
  localWrites : Parents.monitored i = true → Parents.validWrites i j mem req answer

def Output.pure (v : Datum) : Output i j mem req :=
  ⟨⟨v,[]⟩,empty,fun _ => rfl⟩

def Output.update (v : Datum) (c : Change) (plain : tagOrBits (writes c) = none)
    (region : Parents.monitored i = true →
      Parents.localWrite (Parents.writableAt i j) mem req.values c = true) :
    Output i j mem req :=
  ⟨⟨v,[c]⟩,one plain,fun h => Bool.and_eq_true_iff.mpr ⟨region h,rfl⟩⟩

def Output.parent (mon : Parents.monitored i = true) (a : Output i j mem req) (state : T) :
    Parents.Delivery T i j mem req := ⟨a.answer,state,a.localWrites mon⟩

abbrev Program (T : Type) (i j : Nat) (mem : Heap) (req : Request) :=
  Script (Output i j mem req × T)

def Program.erase : Program T i j mem req → Script (Reply × T)
  | .done (r,state) => .done (r.answer,state)
  | .step op next => .step op fun ans => erase (next ans)

def Program.parent (mon : Parents.monitored i = true) :
    Program T i j mem req → Script (Parents.Delivery T i j mem req)
  | .done (r,state) => .done (r.parent mon state)
  | .step op next => .step op fun ans => parent mon (next ans)

theorem Program.same (mon : Parents.monitored i = true) (p : Program T i j mem req) :
    Parents.Delivery.erase (p.parent mon) = p.erase := by
  induction p with
  | done x => cases x;rfl
  | step op next ih =>
    rw [parent,Parents.Delivery.erase,erase]
    exact congrArg (Script.step op) (funext ih)

theorem Program.safe {state : T} {s z : HayateFlow.Cursor}
    {ts : List HayateRustTokens.Token} {xs : List Wire.Bytes}
    (p : Program T i j mem req) (run : p.erase.Returns w s (ans,state) z ts xs) :
    Admissible mem req.values ans.changes := by
  induction p generalizing s z ts xs with
  | done x =>
    obtain ⟨r,out⟩ := x
    rw [erase] at run
    cases run
    exact r.safe
  | step op next ih =>
    rw [erase] at run
    cases run with
    | step _ _ _ _ rest => exact ih _ rest

end Cells
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
