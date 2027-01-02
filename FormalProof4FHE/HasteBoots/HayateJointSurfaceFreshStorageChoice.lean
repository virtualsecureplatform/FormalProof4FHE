module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshStorageScript

@[expose] public section
/-! Enforce the imported method footprint on silent replies and scripted actions at the three protected frames. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustMir (Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open HayateRustEntry (Entry)
open HayateRustAccepted (Surface)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
variable {α S : Type} {i j n k l dst fuel depth : Nat} {a : Call α}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S} {s : Surface}
    {x y : S} {mem post first after : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {v : Entry}
open Parents (Before)
open Loop (Incoming uniqueFrom)
open Loop.Wiring.Prelude (Transition)
variable {back : Incoming}
open HayateRustUllbc (BasicBlock)
open HayateRustUllbcExit (readBits)
open HayateRustUllbcHeap renaming Address → Addr
open Loop.Wiring.Prelude (Walk)
open Parents (batchPrior walk_kept Foreign)
open Loop.Wiring (Kept Outer)
variable {slot ty yes : Nat}
open Parents (Front atCell Seed)
open HayateRustUllbcRelocate (value push)
variable {packet ident : Datum} {idx : Nat}
open Loop.Wiring (Wired)
open HayateRustUllbcCall (Request)
variable {ptr : Addr} {req : Request}
open Cells (Services Choice)
open Erasure (State Base instrument)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open Loop.Wiring.Prelude (Radix Other)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {svc : Services α T}
    {radix : Radix} {other : Other} {start stop : State α T}
variable {note : Erasure.Annotation α T} {func : PureFn}
open HayateRustVerifiers (role)
open Loop (overwrite)
open Loop.Wiring.Prelude (observedSlot)
variable {b : Bool} {last mid : Heap}
variable {site : BatchSite} {refs : List Datum} {output err : Datum}
variable {ad : StatementAdapters}
variable {caller : Logged.Router α T} {d fn : Nat} {pc₀ : Passage S} {ev : Receipt}
    {f : PureFn} {r : RosterMethods} {read : PortReader α}
open Loop Loop.Wiring Loop.Wiring.Prelude
variable {methods₀ : Nat → Nat → Option PureFn} {checker : PureFn}
open Cells (Output)
open HayateFlow (Cursor)
open HayateRustTokens (Token)
open Wire (Bytes)
variable {u v₀ : Base T} {tag : Erasure.Note α} {state : T} {initial stop₀ : Cursor}
  {ts : List Token} {logs : List Bytes} {out : Output i j mem req}
def BoundedChoice (c : Choice α T i j mem req) :=
  ∀ obj setup w u ans v tag, (c.method u).Responds obj setup w u ans v tag →
    permittedWrites i mem req ans = true

def checkChoice : Choice α T i j mem req → Choice α T i j mem req
  | .silent ordinary r => .silent ordinary (checkOutput r)
  | .script ordinary marked body => .script ordinary marked (checkProgram body)
  | _ => .reject

def withStorage (radix : Radix) (svc : Services α T) : Services α T :=
  { svc with select := fun i j x m q =>
      if i == 19 && j == 38 then pureChoice (keyRadix radix) i j m q
      else if scopedFrame i then checkChoice (svc.select i j x m q)
      else svc.select i j x m q }

theorem check_choice (c : Choice α T i j mem req) : BoundedChoice (checkChoice c) := by
  intro obj setup w u ans v tag reply
  cases c with
  | silent ordinary o =>
    rw [checkChoice] at reply
    rw [(reply.unique Logged.Method.pure).1]
    exact check_output o
  | script ordinary marked body =>
    rw [checkChoice,Choice.method] at reply
    cases reply with
    | script run => exact checked_writes _ run
  | _ => cases reply

theorem pure_writes (f : PureFn) :
    BoundedChoice (pureChoice (α := α) (T := T) f i j mem req) := by
  intro obj setup w u ans v tag reply
  unfold pureChoice at reply
  split at reply
  · cases got : f mem req.values <;> rw [got] at reply
    · cases reply
    rw [(reply.unique Logged.Method.pure).1]
    rfl
  cases reply

theorem storage_writes (x : Base T) (active : scopedFrame i = true) :
    BoundedChoice ((withStorage radix svc).select i j x mem req) := by
  simp only [withStorage,active,ite_true]
  split
  · exact pure_writes _
  exact check_choice _

theorem port_writes {c : Choice α T i j mem req} (active : scopedFrame i = true)
    (ok : BoundedChoice c) : BoundedChoice (atPort read c) := by
  cases c with
  | port =>
    simp [scopedFrame] at active
    rcases active with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction
  | _ => exact ok

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
