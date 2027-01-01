module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowSlice

@[expose] public section
/-! Identify the doubly borrowed slice passed to the multiplicity writer with the original rows. -/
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
theorem row_child (safe : RowStorage lib) (fixed : value push packet = packet)
    (data : RowsInPacket api b packet matrix)
    (start : RowArgument (algebraFor v) packet (comparisonAddr api b) origin)
    (call : Nested lib (algebraFor v) 88 67 origin after) :
    RowSliceAt api b packet matrix 2 after := by
  obtain ⟨m,prior,sent⟩ := call
  obtain ⟨ℓ,cell,ptr⟩ := row_slice safe data start prior
  obtain ⟨mid,taken,xs,ops,kept,nested,args⟩ :=
    sent.unpack (keep := []) (by cases v <;> rfl)
  have copy : Parents.ambient 67 m after := ⟨_,_,kept,nested⟩
  have slice := ops.slice (lo := 0) (dst := 124) (a := 46838) (b := 46828) (c := 533)
    (e := 46837) ptr (by cases v <;> rfl) (by cases v <;> rfl)
  refine ⟨2*ℓ+1,(copy.cell cell).trans fixed,?_⟩
  change after (.localSlot (1+1)) = _
  rw [args 1 124 (by cases v <;> rfl),slice,value,(counts_address api b).move]

theorem RowSliceAt.argument (data : RowsInPacket api b packet matrix)
    (slot₂ : RowSliceAt api b packet matrix 2 mem)
    (sent : PreparedAt 67 0 mem middle ev) {left right arg : Datum}
    (shape : ev.request.values = [left,right,arg]) :
    countArgument ev.taken ev.request.values = some matrix := by
  obtain ⟨ℓ,cell,ptr⟩ := slot₂
  have head : middle (.localSlot 8) = localPointer 2 :=
    sent.ops.set (idx := 17) (len := 2) rfl (fun _ => rfl)
  have msg := sent.moved 2 8 rfl
  rw [shape,head] at msg
  have same : arg = localPointer 2 := Option.some.inj msg
  rw [shape,same]
  have saved := sent.saved [2] rfl
  refine count_argument (slice := .pointer (countsAddr api b ℓ)
    (some (storedCounts matrix).length)) ?_ ?_
  · simp only [localPointer,borrowOne,Addr.load,saved.slot_eq (List.mem_singleton_self 2),
      ptr,Datum.present]
  have vector := data ℓ ev.taken ((saved.allocations ℓ).trans cell)
  simp only [borrowSlice,Addr.load,vector,Datum.elements,Option.bind_eq_bind,
    Option.bind_some,ite_true,le_refl,List.take_length]

theorem RowSliceAt.unique {actual : Vec (Vec Index)}
    (data : RowsInPacket api b packet matrix) (slot₂ : RowSliceAt api b packet matrix 2 mem)
    (sent : PreparedAt 67 0 mem middle ev)
    (read : countArgument ev.taken ev.request.values = some actual) :
    actual = matrix := by
  have shaped : ∃ x y z, ev.request.values = [x,y,z] := by
    unfold countArgument at read
    split at read <;> try contradiction
    rename_i x y z shape
    exact ⟨_,_,_,shape⟩
  obtain ⟨_,_,_,eq⟩ := shaped
  exact Option.some.inj (read.symm.trans (slot₂.argument data sent eq))

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
