module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTranscriptLoan

@[expose] public section
/-! Resolve the callback receiver and its captured transcript for the two switching visits. -/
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
theorem closure_loan
    (input : mem (.localSlot 1) = transcriptRef id)
    (site : mutableAt 20 j = some [.arg 3,.field (.deref (.arg 3)) (.adt tag none) 0])
    (free : slot ∉ keep) (arg : carries 20 j 3 d = true)
    (stable : Parents.intact [slot] 20 j = true)
    (make : apart 20 j off 2 1 slot = true)
    (capture : ∀ m : Heap, m (.localSlot 1) = transcriptRef id →
      readPart 20 j off 2 slot m = some (.data tag none [transcriptRef id]))
    (away : apart 20 j (off+3) 2 2 d = true)
    (localRef : ∀ m, readPart 20 j (off+3) 2 d m = some (localPointer slot)) :
    LoansAt 20 j true keep mem := by
  intro loans hit mid taken xs prep p live
  cases Option.some.inj (site.symm.trans hit)
  have packed := prep.body.extract input make capture
  have pointer := prep.body.set away localRef
  have cell := ((prep.hold [slot] stable).slot_eq List.mem_cons_self).trans packed
  have receiver := (prep.argument 3 d arg).trans (congrArg some pointer)
  rcases List.mem_cons.mp live with rfl | rest
  · simp [allowedLoan,follow,receiver,localPointer,Datum.present,Datum.target,offShield,base,
      shield,free]
  cases List.mem_singleton.mp rest
  simp only [allowedLoan,follow,receiver,localPointer,Datum.present,Datum.target,Addr.load,
    cell,Datum.fields,eq_self, and_self,ite_true,Option.bind_eq_bind,Option.bind_some]
  change (!(shield true keep (.allocation (2*(2*id)+1)))) = true
  rw [transcript_cell]
  rfl

set_option maxRecDepth 96000 in
set_option maxHeartbeats 8000000 in
theorem visit_loans (input : mem (.localSlot 1) = transcriptRef id)
    (scratch : 244 ∉ keep ∧ 443 ∉ keep)
    (pc : j = 117 ∨ j = 302) : LoansAt 20 j true keep mem := by
  rcases pc with rfl | rfl
  · refine closure_loan (off := 18) (tag := 647) (slot := 244) (d := 242)
      input (by rfl) scratch.1 rfl rfl rfl ?_ rfl (fun _ => rfl)
    intro m live
    rw [←overwrite live]
    rfl
  refine closure_loan (off := 30) (tag := 650) (slot := 443) (d := 441)
    input (by rfl) scratch.2 rfl rfl rfl ?_ rfl (fun _ => rfl)
  intro m live
  rw [←overwrite live]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
