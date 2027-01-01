module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLinkRecorded

@[expose] public section
/-! Protect a particular proof allocation while permitting writes to a distinct transcript. -/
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
def atRow (d ℓ : Nat) (mem : Heap) :=
  ((mem (.localSlot d)).target.bind base) = some (.allocation ℓ)

/-- A mutable argument may point into the outer heap. Check only the common
base of the submitted proof and the local slots needed until its next use. -/
def rowTarget (keep : List Nat) (root : Option Root) : Root → Bool
  | .localSlot d => keep.contains d
  | .allocation n => decide (root = some (.allocation n))
  | .global _ => false

def staysOff (keep : List Nat) (root : Option Root) (addr : Option Addr) :=
  (addr.bind base).all fun r => !rowTarget keep root r

def rowWrite (keep : List Nat) (d : Nat) (mem : Heap) (xs : List Datum) (c : Change) :=
  staysOff keep ((mem (.localSlot d)).target.bind base) (destination mem xs c)

def RowKept (keep : List Nat) (ℓ : Nat) (mem after : Heap) :=
  ∀ r, rowTarget keep (some (.allocation ℓ)) r = true → after r = mem r

theorem RowKept.refl (keep : List Nat) (ℓ : Nat) (mem : Heap) : RowKept keep ℓ mem mem :=
  fun _ _ => rfl

theorem RowKept.trans (h : RowKept keep ℓ mem middle) (t : RowKept keep ℓ middle after) :
    RowKept keep ℓ mem after := fun r eq => (t r eq).trans (h r eq)

theorem RowKept.slot_eq (h : RowKept keep ℓ mem after) (live : d ∈ keep) :
    after (.localSlot d) = mem (.localSlot d) := h _ (by simp [rowTarget,live])

theorem RowKept.cell (h : RowKept keep ℓ mem after) :
    after (.allocation ℓ) = mem (.allocation ℓ) := h _ (by simp [rowTarget])

theorem RowKept.address (h : RowKept keep ℓ mem after) (live : d ∈ keep)
    (row : atRow d ℓ mem) : atRow d ℓ after := by
  rw [atRow,h.slot_eq live]
  exact row

theorem row_kept (h : Loop.Wiring.Kept keep mem after) : RowKept keep ℓ mem after := by
  intro r live
  cases r with
  | localSlot d => exact h.slot_eq (by simpa [rowTarget] using live)
  | global => contradiction
  | allocation d => exact h.allocations d

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
