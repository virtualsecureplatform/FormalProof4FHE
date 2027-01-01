module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshOracleReceipt

@[expose] public section
/-! Install both key dereferences and the pure column handler underneath the method router. -/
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
theorem installed_oracles (columns : ColumnMethod r.columns)
    (ok : (assembled radix other (scheduledInputs ad r read checker
      (protectedInputs radix (withMethods parameterMethod (withMethods vectorLoan svc))))).Handles
        obj setup w device) (bounds : Cells.Boundary (instrument device note)) :
    OracleMethods (instrument device note) r := by
  let loaded := protectedInputs radix (withMethods parameterMethod (withMethods vectorLoan svc))
  refine ⟨bounds,
    storage_installed (svc := withMethods parameterMethod (withMethods vectorLoan svc)) ok,
    ?_,?_,columns⟩
  · intro b
    exact extra_reader ok (by cases b <;> rfl) (by cases b <;> rfl)
  exact (collectors_installed (svc := withPortReader read (withMethods (sliceServices checker) loaded))
    (radix := radix) (other := other) (ad := ad) (r := r) (note := note) ok).columns

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
