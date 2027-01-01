module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPureResponse

@[expose] public section
/-! Identify a pure service through the scan, parent, comparison, roster and port layers. -/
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
variable {methods₀ : Nat → Nat → Option PureFn}

def withMethods (methods : Nat → Nat → Option PureFn) (svc : Services α T) : Services α T :=
  { svc with select := fun i j x mem q =>
      match methods i j with
      | some f => pureChoice f i j mem q
      | none => svc.select i j x mem q }

def physicalMethods (ad : StatementAdapters) (r : RosterMethods)
    (read : PortReader α) (methods : Nat → Nat → Option PureFn) (svc : Services α T) :=
  withComparison (withAdapters ad (withRosters r (withPortReader read (withMethods methods svc))))

def freeMethod (ad : StatementAdapters) (r : RosterMethods) (i j : Nat) :=
  Parents.untouchedByScans i j && !Parents.allocating i j && (Parents.sliceFn i j).isNone &&
  !compareSite i j && (adapterFn ad i j).isNone && (rosterFn r i j).isNone && !Cells.deferred i j

theorem method_visible (free : freeMethod ad r i j = true)
    (selected : methods₀ i j = some f) (x : Base T) (m : Heap) (q : Request) :
    (assembled radix other (physicalMethods ad r read methods₀ svc)).select i j x m q =
      Loop.StdLib.method x ((f m q.values).map (fun d => ⟨d,[]⟩)) := by
  simp only [freeMethod,Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none] at free
  obtain ⟨⟨⟨⟨⟨⟨scan,box⟩,slice⟩,cmp⟩,conv⟩,roster⟩,ordinary⟩ := free
  simp [Parents.untouchedByScans] at scan
  let total := physicalMethods ad r read methods₀ svc
  have choice : (assembled radix other total).select i j x m q = total.router.select i j x m q := by
    simp only [assembled,Parents.scans,Middle.install,StdLib.install,Prelude.install,
      scan.1.1,scan.1.2,scan.2,Bool.false_eq_true,ite_false,Parents.withParents,box,slice]
    split
    · exact total.same (by assumption)
    rfl
  rw [choice]
  change (total.select i j x m q).method x = _
  simp only [total,physicalMethods,withComparison,cmp,Bool.false_eq_true,ite_false,
    withAdapters,conv,withRosters,roster,withPortReader,withMethods,selected,port_pure]
  exact method_pure ordinary x m q f

theorem method_installed
    (ok : (assembled radix other (physicalMethods ad r read methods₀ svc)).Handles
      obj setup w device)
    (free : freeMethod ad r i j = true) (selected : methods₀ i j = some f) :
    ReadOnlyAt (instrument device note) i j f :=
  read_only_method ok (method_visible free selected)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
