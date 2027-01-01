module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshActionFinal

@[expose] public section
/-! Install the first v17 lift query and its borrowed Option::is_some reader. -/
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

def rowsPresent : PureFn := fun mem args =>
  match args with
  | [.pointer ptr none] =>
    match ptr.load mem with
    | some (.data 169 (some 0) []) => some (.bits 0)
    | some (.data 169 (some 1) [.bits _]) => some (.bits 1)
    | _ => none
  | _ => none

def prefixReaders : Nat → Nat → Option PureFn
  | 7,337 => some liftQuery
  | 7,341 => some rowsPresent
  | _,_ => none

structure PrefixReaders (lib : Imports S) : Prop where
  early : ReadOnlyAt lib 7 337 liftQuery
  present : ReadOnlyAt lib 7 341 rowsPresent

theorem withMethods_overlay (outer inner : Nat → Nat → Option PureFn) (svc : Services α T) :
    withMethods outer (withMethods inner svc) =
    withMethods (fun i j => (outer i j).or (inner i j)) svc := by
  unfold withMethods
  congr 1
  funext i j
  cases h : outer i j <;> simp [h,Option.or]

theorem installed_prefix_readers
    (ok : (assembled radix other (scheduledInputs ad r read checker
      (protectedInputs radix (withMethods parameterMethod
        (withMethods vectorLoan (withMethods prefixReaders svc)))))).Handles
        obj setup w device) : PrefixReaders (instrument device note) := by
  rw [withMethods_overlay vectorLoan] at ok
  constructor <;> apply extra_reader ok <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
