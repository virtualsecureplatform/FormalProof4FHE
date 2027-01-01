module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowRole

@[expose] public section
/-! Prove the rotation transcript is a local loan distinct from the submitted allocation. -/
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
def rotationTranscript : Entry → Nat
  | .direct16 => 99
  | .batch => 145
  | .general17 => 165

set_option maxRecDepth 92000 in
set_option maxHeartbeats 20000000 in
theorem row_rotation_loan (safe : Storage lib)
    (before : Before lib (role true v) (lookupBlock true v) origin mem)
    (ops : Locals (role true v) (lookupBlock true v) mem middle) :
    middle (.localSlot (roleTransmit true v)) = localPointer (rotationTranscript v) := by
  cases v with
  | direct16 =>
    obtain ⟨_,_,start,held,last⟩ := safe.between_calls (i := 5) (j := 168) (src := 160)
      (pcs := [164]) (keep := [199]) before ops (certified_segment (by decide +kernel))
    have moved : _ = localPointer 99 :=
      start.set (d := 199) (idx := 16) (len := 2) rfl (fun _ => rfl)
    exact (last.slot_eq (by decide)).trans ((held.slot (by decide)).trans moved)
  | batch => exact ops.set (idx := 13) (len := 2) rfl (fun _ => rfl)
  | general17 => exact ops.set (idx := 13) (len := 2) rfl (fun _ => rfl)

theorem KeyOrigin.rotation_rows (init : KeyOrigin lib entry packet k)
    (reach : Reach lib pick entry (role true entry.api.kind) x mem xs ans y a)
    (call : Nested lib (role true entry.api.kind) (lookupBlock true entry.api.kind)
      (lookupWrapper true entry.api.kind) (enter (role true entry.api.kind) mem xs) after) :
    RowArgument (lookupWrapper true entry.api.kind) packet (decompositionAddr entry.api true) after := by
  obtain ⟨m,prior,sent⟩ := call
  have actual := init.rotation_live reach prior (by cases entry.api <;> decide +kernel)
  obtain ⟨ℓ,cell,ptr⟩ := actual.proof
  refine role_forward init.fixed sent cell ptr (tx := 2*rotationTranscript entry.api.kind)
    (by omega) ?_
  intro mid ops
  rw [row_rotation_loan init.storage prior ops]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
