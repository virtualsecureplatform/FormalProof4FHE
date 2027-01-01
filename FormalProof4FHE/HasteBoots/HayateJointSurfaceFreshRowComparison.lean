module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowSend

@[expose] public section
/-! Recover the field-one comparison proof loan for all four decomposition verifiers. -/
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
open Parents (readPart)
variable {tx m : Nat} {F : Heap → Prop} {raw₀ : Datum}
open Parents (localPointer atCell Existing)
open WhirProofBytes (Vec Index)
variable {packet : Datum} {path₀ path₁ : Nat → Addr} {matrix : Vec (Vec Index)}
open Loop.Wiring.Prelude (Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
variable {radix : Radix} {other : Other} {solo : Bool} {ℓ₀ : Nat}
def comparisonSlot : Nat → Nat
  | 13 => 94
  | 14 => 189
  | 15 => 82
  | 16 => 163
  | _ => 0

theorem comparison_loaded
    (ops : Locals (lookupWrapper b api.kind) (rowEnd (lookupWrapper b api.kind)) mem middle)
    (ptr : mem (.localSlot (rowSlot (lookupWrapper b api.kind))) =
      .pointer (decompositionAddr api b ℓ) none) :
    middle (.localSlot (comparisonSlot (lookupWrapper b api.kind))) =
      .pointer (comparisonAddr api b ℓ) none := by
  refine ops.extract (lo := 4) (len := 2) ptr ?_ ?_
  · cases b <;> cases api <;> rfl
  intro m live
  rw [←overwrite live]
  cases b <;> cases api <;> rfl

theorem RowArgument.comparisons (safe : RowStorage lib) (fixed : value push packet = packet)
    (start : RowArgument (lookupWrapper b api.kind) packet (decompositionAddr api b) origin)
    (call : Nested lib (lookupWrapper b api.kind) (rowEnd (lookupWrapper b api.kind))
      (innerVerifier api.kind) origin after) :
    RowArgument (innerVerifier api.kind) packet (comparisonAddr api b) after := by
  obtain ⟨ℓ,tx,live,cell,ptr⟩ := start
  obtain ⟨m,prior,sent⟩ := call
  let i := lookupWrapper b api.kind
  have held := safe.reached live (by cases b <;> cases api <;> decide) prior
  have current := (held.slot_eq (by simp [rowLocals])).trans ptr
  refine row_forward sent fixed (held.cell.trans cell) (comparison_address api b)
    (d := rowTransmit i) (n := rowSlot (innerVerifier api.kind) - 1) (tmp := comparisonSlot i)
    ?_ ?_ ?_ ?_ live.separate
    (fun _ ops => safe.forwarded live (by cases b <;> cases api <;> decide) prior ops)
    (fun _ ops => comparison_loaded ops current)
  all_goals cases b <;> cases api <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
