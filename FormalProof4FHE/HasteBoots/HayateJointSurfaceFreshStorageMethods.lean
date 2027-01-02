module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshStorageChoice

@[expose] public section
/-! Preserve the imported write bound through layout, registry, proof, root and statement adapters. -/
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
theorem bounded_layout (active : scopedFrame i = true) (c : Choice α T i j mem req) :
    BoundedChoice (scopedLayout c) := by
  intro obj setup w x ans y tag h
  have writes := scoped_answer _ h
  have empty : layoutReceiver i j = none := by
    simp [scopedFrame] at active
    rcases active with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  apply List.all_eq_true.mpr
  intro c live
  have ok := List.all_eq_true.mp writes c live
  unfold Parents.localWrite at ok
  split at ok <;> try contradiction
  rw [inLayout,empty] at ok
  contradiction

def protectedInputs (radix : Radix) (svc : Services α T) :=
  withLayouts (withStorage radix svc)

theorem bounded_inputs (active : scopedFrame i = true) :
    BoundedChoice ((protectedInputs radix svc).select i j u mem req) := by
  simp only [protectedInputs,withLayouts]
  split
  · exact pure_writes _
  split
  · exact bounded_layout active _
  exact storage_writes _ active

theorem bounded_methods (active : scopedFrame i = true) :
    BoundedChoice ((scheduledInputs ad r read checker (protectedInputs radix svc)).select
      i j u mem req) := by
  simp only [scheduledInputs,physicalMethods,withComparison,withAdapters,withRosters,withPortReader,
    withMethods]
  split
  · exact pure_writes _
  cases adapterFn ad i j
  · cases rosterFn r i j
    · apply port_writes active
      cases sliceServices checker i j
      · exact bounded_inputs active
      exact pure_writes _
    exact pure_writes _
  exact pure_writes _

theorem installed_digits
    (ok : (assembled radix other (scheduledInputs ad r read checker (protectedInputs radix svc))).Handles
      obj setup w device) :
    ReadOnlyAt (instrument device note) 19 38 (keyRadix radix) := by
  apply read_only_method ok
  intro x m q
  rw [scheduledInputs,ordinary_route (ad := ad) (r := r) (by rfl) (by rfl)]
  exact method_pure (i := 19) (j := 38) rfl x m q (keyRadix radix)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
