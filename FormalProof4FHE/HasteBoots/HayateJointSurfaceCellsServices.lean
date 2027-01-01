module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceCellsOutput

@[expose] public section
/-! Produce both the operative method table and its proof of writeback and transcript safety. -/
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

def deferred (i j : Nat) :=
  (i == plainEntry.id || i == liftEntry.id) && j == 0

/-- A silent method can still update Rust storage. Adaptive actions
require a recorded site, and the PCS port is an inner verifier call. -/
inductive Choice (α T : Type) (i j : Nat) (mem : Heap) (req : Request)
  | reject
  | silent (ordinary : deferred i j = false) (result : Output i j mem req)
  | script (ordinary : deferred i j = false) (marked : reference (siteHooks i j) ≠ none) (body : Program T i j mem req)
  | port (verified : deferred i j = true) (marked : reference (siteHooks i j) ≠ none) (inner : Parents.monitored i = false)
      (left : Bool) (version : HayateLocations.Version) (gates roots : Nat)
      (args : Call α) (reply : HayateFlow.Cursor → Output i j mem req × T)

def Choice.method (x : Base T) : Choice α T i j mem req → Logged.Method α T
  | .reject => .reject
  | .silent _ r => .script (.done (r.answer,x.2))
  | .script _ _ p => .script p.erase
  | .port _ _ _ b v k n c f => .pcs b v k n c fun y => ((f y).1.answer,(f y).2)

theorem Choice.law (choice : Choice α T i j mem req) :
    Law i j start mem req (choice.method start) := by
  cases choice with
  | reject => exact rejected
  | silent ordinary r =>
    intro obj a w ans stop tag ret
    obtain ⟨rfl,same,note⟩ := ret.unique Logged.Method.pure
    exact ⟨r.safe,fun _ => ⟨same,note⟩⟩
  | script ordinary marked p =>
    intro obj a w ans stop tag ret
    rw [method] at ret
    cases ret with
    | script run => exact ⟨p.safe run,fun h => (marked h).elim⟩
  | port verified marked inner b v k n c f =>
    intro obj a w ans stop tag ret
    rw [method] at ret
    cases ret with
    | pcs => exact ⟨(f _).1.safe,fun h => (marked h).elim⟩

def Choice.parent (x : Base T) (mon : Parents.monitored i = true) :
    Choice α T i j mem req → Option (Script (Parents.Delivery T i j mem req))
  | .reject => none
  | .silent _ r => some (.done (r.parent mon x.2))
  | .script _ _ p => some (p.parent mon)
  | .port .. => none

structure Services (α T : Type) where
  select : ∀ (i j : Nat), Base T → (mem : Heap) → (req : Request) → Choice α T i j mem req
  payload : Payload

namespace Services
variable (svc : Services α T)

def router : Router α T where
  select i j x mem req := (svc.select i j x mem req).method x
  payload := svc.payload
  cleanup := Parents.discard

def parents : Parents.ParentMethods T := fun i j x mem req =>
  if h : Parents.monitored i then (svc.select i j x mem req).parent x h else none

theorem controlled : Controlled svc.router := fun _ _ _ _ _ => Choice.law _

theorem same (mon : Parents.monitored i = true) :
    Parents.localMethod svc.parents i j start mem req = svc.router.select i j start mem req := by
  simp only [Parents.localMethod,parents,dite_eq_left mon,router]
  cases svc.select i j start mem req with
  | reject | silent => rfl
  | script ordinary marked p => simp only [Choice.parent,Choice.method,Program.same]
  | port verified marked inner => rw [mon] at inner;contradiction

theorem localControl : LocalControl α svc.parents := by
  intro i j x mem req
  by_cases mon : Parents.monitored i = true
  · rw [svc.same mon]
    exact svc.controlled _ _ _ _ _
  simp only [Parents.localMethod,parents,dite_eq_right mon]
  exact rejected

theorem boundary (ok :
    (Parents.scans radix other (Parents.withParents svc.parents svc.router)).Handles
      obj setup w device) :
    Boundary (instrument device
      ((Parents.scans radix other (Parents.withParents svc.parents svc.router)).note obj setup w)) :=
  complete svc.controlled svc.localControl ok

end Services

end Cells
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
