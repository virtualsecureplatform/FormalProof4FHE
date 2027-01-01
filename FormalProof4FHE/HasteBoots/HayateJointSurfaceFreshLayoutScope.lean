module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshOrdinaryRoute

@[expose] public section
/-! Restrict layout helpers to their Rust mutable receiver and leave all other service points unchanged. -/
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
def queryRows : Nat → Nat → Bool
  | 5,256 | 6,332 | 7,445 => true
  | _,_ => false

/-- These are the ordinary calls between collection and the first
Vec dereference. They do not use the transcript. -/
def buildsLayouts : Nat → Nat → Bool
  | 5,260 | 5,262
  | 6,339 | 6,342 | 6,345 | 6,354 | 6,358 | 6,359 | 6,362 | 6,363
  | 6,368 | 6,372 | 6,376 | 6,379 | 6,383 | 6,387
  | 7,458 | 7,464 | 7,471 | 7,489 | 7,501 | 7,502 | 7,509 | 7,510
  | 7,518 | 7,523 | 7,527 | 7,530 => true
  | _,_ => false

/-- Iteration advances the range. Push and extend mutate the separate
layout Vec. Other calls take their inputs by value or shared reference. -/
def layoutReceiver : Nat → Nat → Option Nat
  | 6,354 => some 478
  | 7,489 => some 634
  | 6,362 | 6,363 | 6,372 | 6,379 | 6,387 => some 470
  | 7,509 | 7,510 | 7,523 | 7,530 => some 626
  | _,_ => none

def inLayout (i j d : Nat) := layoutReceiver i j == some d

def localLayout (i j : Nat) (m : Heap) (q : Request) (answer : Reply) :=
  answer.changes.all (Parents.localWrite (inLayout i j) m q.values)

def scopedLayout : Choice α T i j mem req → Choice α T i j mem req
  | .silent proof out =>
    if localLayout i j mem req out.answer then .silent proof out else .reject
  | _ => .reject

def withLayouts (svc : Services α T) : Services α T :=
  { svc with select := fun i j x m q =>
      if queryRows i j then pureChoice liftQuery i j m q
      else if buildsLayouts i j then scopedLayout (svc.select i j x m q)
      else svc.select i j x m q }

theorem scoped_silent (ordinary : Cells.deferred i j = false)
    (out : Cells.Output i j mem req) (ok : localLayout i j mem req out.answer = true) :
    scopedLayout (.silent (α := α) (T := T) ordinary out) = .silent ordinary out := by
  rw [scopedLayout,ite_eq_left ok]

theorem scoped_answer {tag : Erasure.Note α} {u v : Base T}
    (choice : Choice α T i j mem req)
    (h : ((scopedLayout choice).method u).Responds obj setup w u ans v tag) :
    localLayout i j mem req ans = true := by
  cases choice with
  | silent ordinary out =>
    rw [scopedLayout] at h
    split at h
    · rwa [(h.unique Logged.Method.pure).1]
    cases h
  | _ => cases h

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
