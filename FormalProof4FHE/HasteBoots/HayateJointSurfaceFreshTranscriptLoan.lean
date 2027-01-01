module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshShieldTransfer

@[expose] public section
/-! Identify transcript loans made in place or saved over earlier calls. -/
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
def transcriptRef (id : Nat) := Datum.pointer (.root (.allocation (2*(2*id)+1))) none

theorem sent_loan
    (arg : carries i j n d = true) (site : mutableAt i j = some [.arg n])
    (load : ∀ m, Locals i j mem m → m (.localSlot d) = .pointer (.root loc) none)
    (free : shield key keep loc = false) :
    LoansAt i j key keep mem := by
  intro loans hit mid taken xs prep p live
  cases Option.some.inj (site.symm.trans hit)
  cases List.mem_singleton.mp live
  have ref := (prep.argument n d arg).trans (congrArg some (load _ prep.body))
  simp only [allowedLoan,follow,ref,Datum.present,Datum.target,Option.bind_eq_bind,
    Option.bind_some,offShield,base,Option.any_some,free,Bool.not_false]

theorem immediate_loan
    (input : mem (.localSlot 1) = transcriptRef id)
    (arg : carries i j 0 d = true) (site : mutableAt i j = some [.arg 0])
    (away : apart i j off 1 1 d = true)
    (load : ∀ m : Heap, m (.localSlot 1) = transcriptRef id →
      readPart i j off 1 d m = some (transcriptRef id)) :
    LoansAt i j true keep mem :=
  sent_loan arg site (fun _ ops => ops.extract input away load) (transcript_cell id)

theorem earlier_loan
    (safe : Storage lib) (prior : Before lib i j origin mem)
    (input : mem (.localSlot 1) = transcriptRef id)
    (arg : carries i j 0 d = true) (site : mutableAt i j = some [.arg 0])
    (path : between i j src pcs [1,d] back = true)
    (fixed : (source i src).any (fun b => b.body.all (operation [1])) = true)
    (away : apart i src off 1 1 d = true)
    (load : ∀ m : Heap, m (.localSlot 1) = transcriptRef id →
      readPart i src off 1 d m = some (transcriptRef id)) :
    LoansAt i j true keep mem := by
  apply sent_loan arg site _ (transcript_cell id)
  intro m ops
  obtain ⟨_,_,start,saved,last⟩ := safe.between_calls prior ops path
  have held := start.kept (keep := [1]) fixed
  have live := (held.slot_eq List.mem_cons_self).symm.trans
    ((saved.slot List.mem_cons_self).symm.trans input)
  exact (last.slot_eq (List.mem_cons_of_mem _ List.mem_cons_self)).trans
    ((saved.slot (List.mem_cons_of_mem _ List.mem_cons_self)).trans (start.extract live away load))

theorem direct_loan
    (safe : Storage lib) (prior : Before lib 5 j origin mem)
    (arg : carries 5 j n d = true) (site : mutableAt 5 j = some [.arg n])
    (path : between 5 j src pcs [d] back = true)
    (away : apart 5 src off 2 2 d = true)
    (load : ∀ m, readPart 5 src off 2 d m = some (localPointer 99))
    (free : 99 ∉ keep) :
    LoansAt 5 j false keep mem := by
  apply sent_loan arg site (loc := .localSlot 99) _ (by simp [shield,free])
  intro m ops
  obtain ⟨_,_,start,saved,last⟩ := safe.between_calls prior ops path
  exact (last.slot_eq List.mem_cons_self).trans
    ((saved.slot List.mem_cons_self).trans (start.set away load))

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
