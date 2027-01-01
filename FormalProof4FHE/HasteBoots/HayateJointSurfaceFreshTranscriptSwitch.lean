module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTranscriptDirect
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTranscriptClosure

@[expose] public section
/-! Resolve every mutable nested argument before either switching schedule check. -/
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
def singleLoans : List Nat := [30,153,175,92,192]

set_option maxRecDepth 96000 in
set_option maxHeartbeats 15000000 in
theorem single_loans (safe : Storage lib) (prior : Before lib 19 j origin mem)
    (input : mem (.localSlot 1) = transcriptRef id)
    (pc : j ∈ singleLoans) : LoansAt 19 j true keep mem := by
  simp [singleLoans] at pc
  rcases pc with rfl | rfl | rfl | rfl | rfl
  · refine earlier_loan (d := 34) (src := 23) (pcs := [26,28]) (off := 4)
      safe prior input rfl rfl (certified_segment (by decide +kernel)) rfl rfl ?_
    intro m live
    rw [←overwrite live]
    rfl
  · refine earlier_loan (d := 188) (src := 146) (pcs := [148,150,151]) (off := 7)
      safe prior input rfl rfl (certified_segment (by decide +kernel)) rfl rfl ?_
    intro m live
    rw [←overwrite live]
    rfl
  · refine earlier_loan (d := 219) (src := 172) (pcs := []) (off := 8)
      safe prior input rfl rfl (certified_segment (by decide +kernel)) rfl rfl ?_
    intro m live
    rw [←overwrite live]
    rfl
  · refine immediate_loan (d := 121) (off := 5) input rfl rfl rfl ?_
    intro m live
    rw [←overwrite live]
    rfl
  · refine immediate_loan (d := 243) (off := 7) input rfl rfl rfl ?_
    intro m live
    rw [←overwrite live]
    rfl

def batchLoans : List Nat := [251,164,278,117,302]

set_option maxRecDepth 96000 in
set_option maxHeartbeats 15000000 in
theorem batch_loans (safe : Storage lib) (prior : Before lib 20 j origin mem)
    (input : mem (.localSlot 1) = transcriptRef id)
    (scratch : 244 ∉ keep ∧ 443 ∉ keep)
    (pc : j ∈ batchLoans) : LoansAt 20 j true keep mem := by
  simp [batchLoans] at pc
  rcases pc with rfl | rfl | rfl | visits
  · refine earlier_loan (d := 387) (src := 247) (pcs := []) (off := 8)
      safe prior input rfl rfl (certified_segment (by decide +kernel)) rfl rfl ?_
    intro m live
    rw [←overwrite live]
    rfl
  · refine immediate_loan (d := 277) (off := 8) input rfl rfl rfl ?_
    intro m live
    rw [←overwrite live]
    rfl
  · refine immediate_loan (d := 415) (off := 12) input rfl rfl rfl ?_
    intro m live
    rw [←overwrite live]
    rfl
  exact visit_loans input scratch visits

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
