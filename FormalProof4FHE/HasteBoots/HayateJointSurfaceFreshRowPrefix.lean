module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowRegion

@[expose] public section
/-! Retain the original row pointer and proof allocation through all lookup prefix iterations. -/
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
theorem RowStorage.prefix_history (safe : RowStorage lib) (start : RowLive i ℓ tx origin)
    (active : i ∈ rowFrames) (prior : Before lib i (rowEnd i) origin mem) :
    Parents.History lib i (rowEnd i) origin mem (RowKept (rowLocals i) ℓ origin) := by
  have checked := List.all_eq_true.mp row_regions i active
  simp only [rowValid,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨top,sub⟩,closed⟩,valid⟩ := checked
  apply row_history prior (by simp [inInterval]) closed top (RowKept.refl _ _ _)
  intro j before after zone history kept tr
  obtain ⟨code,loans⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid _ zone)
  have held := start.kept kept
  apply kept.trans
  apply row_transition tr (by simp [rowLocals]) held.proof
    (safe.protects zone sub) safe.clean _ code
  rcases Bool.or_eq_true_iff.mp loans with loan | empty
  · exact held.borrowed safe history (fun _ => start.kept) active (List.contains_iff_mem.mp loan)
  exact no_row_loans empty

theorem row_last (prior : Parents.History lib i j origin mem F) : F mem := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ok,_⟩ := prior
  exact ok

theorem RowStorage.reached (safe : RowStorage lib) (start : RowLive i ℓ tx origin)
    (active : i ∈ rowFrames) (prior : Before lib i (rowEnd i) origin mem) :
    RowKept (rowLocals i) ℓ origin mem := row_last (safe.prefix_history start active prior)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
