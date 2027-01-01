module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowRotation

@[expose] public section
/-! Separate the switched transcript from the submitted allocation across both relay calls. -/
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
set_option maxRecDepth 96000 in
set_option maxHeartbeats 18000000 in
theorem row_key_loan (safe : Storage lib)
    (before : Before lib (role false v) (lookupBlock false v) origin mem)
    (ops : Locals (role false v) (lookupBlock false v) mem middle)
    (initial : mem (.localSlot 1) = transcriptRef tx) :
    middle (.localSlot (roleTransmit false v)) = transcriptRef tx := by
  cases v with
  | direct16 =>
    obtain ⟨_,_,start,held,last⟩ := safe.between_calls (i := 19) (j := 175) (src := 172)
      (pcs := []) (keep := [1,219]) before ops (certified_segment (by decide +kernel))
    have kept := start.kept (keep := [1]) rfl
    have live := (kept.slot_eq List.mem_cons_self).symm.trans
      ((held.slot List.mem_cons_self).symm.trans initial)
    have moved := start.extract (lo := 8) (len := 1) (dst := 219)
      (val := transcriptRef tx) live rfl (by
        intro m ref
        rw [←overwrite ref]
        rfl)
    exact (last.slot_eq (by decide)).trans ((held.slot (by decide)).trans moved)
  | _ =>
    refine ops.extract (lo := 12) (len := 1) initial rfl ?_
    intro m ref
    rw [←overwrite ref]
    rfl

theorem KeyOrigin.switch_rows (init : KeyOrigin lib entry packet k)
    (std : PreludeMethods lib radix other) (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (one : entry.api.kind = .direct16 → k = 1)
    (reach : Reach lib pick entry (role false entry.api.kind) x mem xs ans y a)
    (call : Nested lib (role false entry.api.kind) (lookupBlock false entry.api.kind)
      (lookupWrapper false entry.api.kind) (enter (role false entry.api.kind) mem xs) after) :
    RowArgument (lookupWrapper false entry.api.kind) packet (decompositionAddr entry.api false)
      after := by
  obtain ⟨m,prior,sent⟩ := call
  let solo := HayateRustRoles.singleGate entry.api.kind
  have same : role false entry.api.kind = (keySite solo).path.method := by
    unfold solo; cases entry.api <;> rfl
  have use := prior
  rw [same] at reach use
  obtain ⟨start,packet₀⟩ := init.frame reach (fun h =>
    one (by unfold solo at h; cases e : entry.api <;> rw [e] at h <;> first | rfl | contradiction))
  have live := init.storage.key_live start std read use (by unfold solo; cases entry.api <;> rfl)
  obtain ⟨id,transcript⟩ := live.transcript start
  obtain ⟨ℓ,secure,cell,ptr⟩ := packet₀.saved live.inputs
  have separate : 2*(2*id)+1 ≠ ℓ := by
    intro eq
    rw [←eq,transcript_cell] at secure
    contradiction
  refine role_forward init.fixed sent cell ptr (tx := 2*(2*(2*id)+1)+1) (by omega) ?_
  intro mid ops
  rw [row_key_loan init.storage prior ops transcript]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
