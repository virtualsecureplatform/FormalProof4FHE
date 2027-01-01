module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowSites

@[expose] public section
/-! Keep a borrowed transcript reference through intervening calls in a single lookup frame. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustMir (Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request prepare)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustAccepted (Surface)
open HayateRustEntry (Entry)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps moved_slot Sends Before)
open Loop.Wiring (Kept Outer)
open Loop.Wiring.Scratch (locals_kept prepared_kept)
variable {α S : Type} {i j k n d fuel depth : Nat} {a : Call α}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {x y : S} {mem post after taken middle : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {ev : Receipt} {lift : Bool}
    {keep : List Nat} {ptr : Addr} {raw : Datum} {cells : PortCells}
open HayateRustUllbcMirror (Mirror)
open HayateRustUllbcRelocate (map_eq)
variable {ys : List Datum} {req : Request}
open Loop (overwrite Incoming uniqueFrom)
open Loop.Wiring.Prelude (observedSlot Transition)
open Parents (apart reborrow)

open HayateRustUllbcHeap (Root)
open HayateRustUllbcEffects (Change base destination follow store_away Path)
open HayateRustUllbcWriteback (Updates)
open HayateRustUllbc (Invocation End BasicBlock Place)
open HayateRustUllbcExit (leave drop)
open Loop.Wiring.Scratch (direct allowed writable operation write_kept take_kept unchanged)
open Parents (AtExit Issued Prepared mutableAt Nested)
open Loop.Wiring.Prelude (Walk)
open HayateRustVerifiers (role)
variable {cs : List Change} {c : Change} {loans : List Path} {loc : Root}
    {inv : Invocation} {exit : End} {bb : BasicBlock} {event : Option Receipt}
    {pc : Option Nat} {ℓ src dst off len idx tag slot fn tmp : Nat} {origin : Heap}
    {pcs more : List Nat} {back : Incoming} {api : Surface} {b : Bool} {v : Entry}
theorem RowStorage.sequence (safe : RowStorage lib) (path : Walk lib i pcs mem after)
    (sub : keep.all (rowSlots i).contains = true) (live : rowSlot i ∈ keep)
    (valid : pcs.all (fun j => (rowPrior i).contains j && plainBlock keep i j) = true)
    (ref : atRow (rowSlot i) ℓ mem) :
    RowKept keep ℓ mem after := by
  induction path with
  | nil => exact .refl _ _ _
  | cons first _ ih =>
    obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨zone,block⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨code,empty⟩ := Bool.and_eq_true_iff.mp block
    have step := row_transition first live ref
      (safe.protects (List.contains_iff_mem.mp zone) sub) safe.clean (no_row_loans empty) code
    exact step.trans (ih tail (step.address live ref))

theorem RowStorage.sent (safe : RowStorage lib) (tr : Transition lib i j mem after)
    (sub : keep.all (rowSlots i).contains = true) (live : rowSlot i ∈ keep)
    (zone : j ∈ rowPrior i) (stable : (source i j).any
      (fun b => b.body.all (operation [1,rowSlot i])) = true)
    (code : plainExit keep i j = true) (ref : atRow (rowSlot i) ℓ mem) :
    ∃ m, Locals i j mem m ∧ RowKept keep ℓ m after := by
  obtain ⟨p,fuel,depth,valid,rfl,rfl,rfl⟩ := tr
  simp only [plainExit,valid.hit,Option.any_some,Bool.and_eq_true] at code
  have ops : Locals i p.number p.mem p.middle := ⟨_,valid.hit,valid.localRun⟩
  have saved := ops.kept (keep := [1,rowSlot i]) stable
  have current := (row_kept saved).address (List.mem_cons_of_mem _ List.mem_cons_self) ref
  exact ⟨_,ops,row_exit (safe.protects zone sub) live current safe.clean
    (no_row_loans code.2) code.1 valid.hit rfl valid.localRun valid.called valid.leaves⟩

def rowSegment (i j src : Nat) (pcs : List Nat) (d : Nat) (back : Incoming) :=
  let keep := [1,rowSlot i,d]
  keep.all (rowSlots i).contains && uniqueFrom i back && decide (i < count) &&
    Parents.segment back (src :: pcs).reverse j src && (rowPrior i).contains src &&
    (source i src).any (fun b => b.body.all (operation [1,rowSlot i])) &&
    plainExit keep i src &&
    pcs.all (fun pc => (rowPrior i).contains pc && plainBlock keep i pc) &&
    (source i j).any (fun b => b.body.all (operation keep))

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
