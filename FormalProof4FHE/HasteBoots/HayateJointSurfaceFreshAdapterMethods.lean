module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshSubmittedSizes

@[expose] public section
/-! Route the two v17 converters and three Vec::deref sites through the typed service table. -/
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
open Parents (Locals carries keeps moved_slot)
open Loop.Wiring.Prelude (GateSlice Walk)
open Loop.Wiring.Scratch (locals_kept prepared_kept)
open Loop (overwrite)
variable {keep : List Nat} {rows : List Datum} {wiredInput : Bool}
    {fn d : Nat} {e : Datum}
variable {ad : StatementAdapters} {r : Conversion} {wires : Bool}
    {mid : Heap}
open Parents (Nested Front)
open HayateRustUllbcRelocate renaming address → migrate

def adapterFn (ad : StatementAdapters) : Nat → Nat → Option PureFn
  | 2,2 => some (conversion 60 ad.wire)
  | 3,0 => some (conversion 51 ad.nand)
  | 2,0 | 2,10 | 3,8 => some derefVec
  | _,_ => none

def withAdapters (ad : StatementAdapters) (svc : Services α T) : Services α T :=
  { svc with select := fun i j x m q =>
      match adapterFn ad i j with
      | some f => pureChoice f i j m q
      | none => svc.select i j x m q }

theorem adapters_installed
    (ok : (assembled radix other (withComparison (withAdapters ad svc))).Handles
      obj setup w device) : Adapts (instrument device note) ad := by
  let combined := withComparison (withAdapters ad svc)
  constructor
  all_goals
    apply provides_method ok
    intro x m q
  · change Parents.localMethod combined.parents wired.id 2 x m q = _
    rw [combined.same rfl]
    exact method_pure (i := wired.id) (j := 2) rfl x m q (conversion 60 ad.wire)
  · change Parents.localMethod combined.parents v17.id 0 x m q = _
    rw [combined.same rfl]
    exact method_pure (i := v17.id) (j := 0) rfl x m q (conversion 51 ad.nand)
  · change Parents.localMethod combined.parents wired.id 10 x m q = _
    rw [combined.same rfl]
    exact method_pure (i := wired.id) (j := 10) rfl x m q derefVec
  · change Parents.localMethod combined.parents v17.id 8 x m q = _
    rw [combined.same rfl]
    exact method_pure (i := v17.id) (j := 8) rfl x m q derefVec

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
