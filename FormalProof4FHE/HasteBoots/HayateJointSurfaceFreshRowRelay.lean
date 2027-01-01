module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowSegments

@[expose] public section
/-! Recover the same mutable transcript reference after a verified chain of ordinary imports. -/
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
def rowBack : Nat → Incoming
  | 13 => fun
    | 12 => some 7
    | 62 => some 58
    | 66 => some 62
    | 69 => some 66
    | _ => none
  | 14 => fun
    | 116 => some 110
    | 122 => some 116
    | _ => none
  | 15 => fun
    | 49 => some 45
    | 53 => some 49
    | 56 => some 53
    | _ => none
  | 16 => fun
    | 98 => some 92
    | 104 => some 98
    | _ => none
  | 22 => fun
    | 34 => some 32
    | _ => none
  | _ => fun _ => none

def txCell (t : Nat) := Datum.pointer (.root (.allocation t)) none

theorem RowStorage.relay {tx : Nat} {F : Heap → Prop}
    (safe : RowStorage lib) (last : Locals i j mem middle)
    (prior : Parents.History lib i j origin mem F)
    (hold : ∀ m, F m → atRow (rowSlot i) ℓ m ∧ m (.localSlot 1) = txCell tx)
    (cert : rowSegment i j src pcs d (rowBack i) = true)
    (arg : apart i src off 1 1 d = true)
    (load : ∀ m : Heap, m (.localSlot 1) = txCell tx →
        Parents.readPart i src off 1 d m = some (txCell tx)) :
    middle (.localSlot d) = txCell tx := by
  simp only [rowSegment,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at cert
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨sub,unique⟩,top⟩,chain⟩,zone⟩,fixed⟩,first⟩,tail⟩,endOps⟩ := cert
  obtain ⟨_,held,path⟩ := prior.segment unique top chain
  obtain ⟨_,sent,rest⟩ := path.uncons
  obtain ⟨ref,cell⟩ := hold _ held
  have live : rowSlot i ∈ [1,rowSlot i,d] := by simp
  obtain ⟨_,start,step⟩ := safe.sent sent sub live zone fixed first ref
  have liveAt := (row_kept (start.kept (keep := [1,rowSlot i]) fixed)).address
    (by simp) ref
  have saved := step.trans (safe.sequence rest sub live tail (step.address live liveAt))
  rw [(last.kept (keep := [1,rowSlot i,d]) endOps).slot_eq (by simp),
    saved.slot_eq (by simp),start.extract cell arg load]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
