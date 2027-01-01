module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGlobalOrigin

@[expose] public section
/-! Establish the empty change list for each translated column and root collection. -/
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
structure PureCollectors (lib : Imports S) (r : RosterMethods) : Prop where
  columns : ∀ b, ReadOnlyAt lib (columnMethod b) 21 r.columns
  single : ∀ b, ReadOnlyAt lib (directMethod b) (directPc b) r.single
  batch : ∀ site : BatchSite, ReadOnlyAt lib site.path.method site.path.collect r.batch

theorem PureCollectors.provides (ok : PureCollectors lib r) : Collects lib r :=
  ⟨fun b => (ok.columns b).provides,fun b => (ok.single b).provides,
    fun site => (ok.batch site).provides⟩

theorem collectors_installed
    (ok : (assembled radix other (withComparison (withAdapters ad (withRosters r svc)))).Handles
      obj setup w device) : PureCollectors (instrument device note) r := by
  let combined := withComparison (withAdapters ad (withRosters r svc))
  constructor
  · intro b
    apply read_only_method ok
    intro x m q
    cases b
    · exact method_pure (i := switchOracles.id) (j := 21) rfl x m q r.columns
    exact method_pure (i := mainOracles.id) (j := 21) rfl x m q r.columns
  · intro b
    apply read_only_method ok
    intro x m q
    cases b
    · exact method_pure (i := key.id) (j := 282) rfl x m q r.single
    exact method_pure (i := direct.id) (j := 254) rfl x m q r.single
  · intro site
    apply read_only_method ok
    intro x m q
    cases site
    · change Parents.localMethod combined.parents fused.id 325 x m q = _
      rw [combined.same rfl]
      exact method_pure (i := fused.id) (j := 325) rfl x m q r.batch
    · change Parents.localMethod combined.parents prefixed.id 428 x m q = _
      rw [combined.same rfl]
      exact method_pure (i := prefixed.id) (j := 428) rfl x m q r.batch
    exact method_pure (i := keyBatch.id) (j := 365) rfl x m q r.batch

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
