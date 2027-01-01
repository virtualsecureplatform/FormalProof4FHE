module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLayoutScope

@[expose] public section
/-! Install the geometry reader and confine every successful layout update to its ordinary receiver. -/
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
structure LayoutMethods (lib : Imports S) : Prop where
  rows : ∀ i j, queryRows i j = true → ReadOnlyAt lib i j liftQuery
  writes : ∀ i j x m q ans y, buildsLayouts i j = true →
    lib.foreign i j x m q = some (ans,y) → localLayout i j m q ans = true

theorem layout_free (ad : StatementAdapters) (r : RosterMethods) (checker : PureFn)
    (hit : queryRows i j || buildsLayouts i j) :
    freeMethod ad r i j = true ∧ sliceServices checker i j = none := by
  rcases Bool.or_eq_true_iff.mp hit with left | right
  · unfold queryRows at left
    split at left <;> first | contradiction | exact ⟨rfl,rfl⟩
  unfold buildsLayouts at right
  split at right <;> first | contradiction | exact ⟨rfl,rfl⟩

theorem layout_installed
    (ok : (assembled radix other (scheduledInputs ad r read checker (withLayouts svc))).Handles
      obj setup w device) : LayoutMethods (instrument device note) := by
  constructor
  · intro i j query
    obtain ⟨free,unused⟩ := layout_free ad r checker (i := i) (j := j) (by rw [query]; rfl)
    apply read_only_method ok
    intro x m q
    rw [scheduledInputs,ordinary_route free unused,withLayouts]
    simp only [query,ite_true]
    exact method_pure (i := i) (j := j)
      (by unfold queryRows at query; split at query <;> first | contradiction | rfl) x m q liftQuery
  intro i j x m q ans y hit called
  obtain ⟨⟨out,state⟩,ret,eq⟩ := Option.map_eq_some_iff.mp called
  cases eq
  obtain ⟨_,resp⟩ := ok.response _ _ _ _ _ _ _ ret
  obtain ⟨free,unused⟩ := layout_free ad r checker (i := i) (j := j) (by simp [hit])
  have diff : queryRows i j = false := by
    unfold buildsLayouts at hit
    split at hit <;> first | contradiction | rfl
  rw [scheduledInputs,ordinary_route free unused,withLayouts] at resp
  simp only [diff,Bool.false_eq_true,ite_false,hit,ite_true] at resp
  exact scoped_answer _ resp

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
