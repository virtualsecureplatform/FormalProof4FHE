module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTranscriptPaths

@[expose] public section
/-! Trace the six direct-verifier mutable arguments to local transcript slot 99. -/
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
variable {m₁ m₂ m₃ m₄ m₅ m₆ : Heap} {err : Datum} {f : PureFn}
variable {bs : BorrowSite} {s : ScheduleSite} {fn : Nat} {rows : List Datum}
open Loop.Wiring.Prelude (ReadOnly clear)
variable {q : Passage S} {m₇ : Heap}
variable {e : Receipt} {z : Heap} {rs : ScheduleRefs}
open HayateRustVerifiers (role)
variable {b : Bool} {v : Entry} {r : Passage S}
variable {idx : Nat} {w : Heap}
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
open HayateRustUllbcHeap (operand)
open Loop.Wiring.Prelude (keyConfig switchingConfig)
variable {src dst ty off : Nat} {place : Place}
variable {solo : Bool}
open HayateRustUllbcHeap (Root)
open HayateRustUllbcEffects (Change)
open HayateRustUllbcEffects (base destination follow store_away Path)
open HayateRustUllbcWriteback (Updates)
variable {key : Bool} {cs : List Change} {c : Change} {loans : List Path}
    {loc : Root} {more : List Nat}
open HayateRustUllbc (Invocation End BasicBlock)
open HayateRustUllbcExit (leave drop)
open Loop.Wiring.Scratch (direct allowed writable operation write_kept take_kept unchanged)
open Parents (AtExit Issued Prepared mutableAt)
variable {inv : Invocation} {exit : End} {bb : BasicBlock} {event : Option Receipt}
variable {pc : Option Nat}
open Loop.Wiring.Prelude (Walk)
open Loop (indexAt countWith)
open Parents (segment localPointer)
variable {pcs : List Nat} {back : Incoming} {origin : Heap}
open Parents (readPart)
variable {id tag slot : Nat}
def directLoans : List Nat := [145,168,198,214,266,297]

set_option maxRecDepth 90000 in
set_option maxHeartbeats 16000000 in
theorem direct_loans (safe : Storage lib) (prior : Before lib 5 j origin mem)
    (pc : j ∈ directLoans) (free : 99 ∉ keep) : LoansAt 5 j false keep mem := by
  simp [directLoans] at pc
  rcases pc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact direct_loan (d := 165) (n := 0) (src := 139) (pcs := [141,143]) (off := 7)
      safe prior rfl rfl (certified_segment (by decide +kernel)) rfl (fun _ => rfl) free
  · exact direct_loan (d := 199) (n := 0) (src := 160) (pcs := [164]) (off := 16)
      safe prior rfl rfl (certified_segment (by decide +kernel)) rfl (fun _ => rfl) free
  · exact direct_loan (d := 224) (n := 0) (src := 175) (pcs := [179,182,185,187,191,194,196]) (off := 14)
      safe prior rfl rfl (certified_segment (by decide +kernel)) rfl (fun _ => rfl) free
  · exact direct_loan (d := 271) (n := 0) (src := 209) (pcs := [212]) (off := 13)
      safe prior rfl rfl (certified_segment (by decide +kernel)) rfl (fun _ => rfl) free
  · exact direct_loan (d := 411) (n := 1) (src := 261) (pcs := [263]) (off := 9)
      safe prior rfl rfl (certified_segment (by decide +kernel)) rfl (fun _ => rfl) free
  · exact direct_loan (d := 393) (n := 1) (src := 292) (pcs := []) (off := 16)
      safe prior rfl rfl (certified_segment (by decide +kernel)) rfl (fun _ => rfl) free

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
