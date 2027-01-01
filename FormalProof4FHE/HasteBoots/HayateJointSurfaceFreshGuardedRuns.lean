module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGuardedPaths

@[expose] public section
/-! Lift the static checks to every dynamic execution of the direct and switching prefixes. -/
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
variable {P : Heap → Prop} {exceptions : List Nat}
theorem Storage.direct_prefix (safe : Storage lib) (seen : Before lib 5 286 origin mem) :
    Loop.Wiring.Kept [1,2,4] origin mem := by
  apply seen.kept direct_guard.1 (by decide) rfl
  intro j m m' live prior tr
  have member : j ∈ directPrefix := by simpa using live
  have code := List.all_eq_true.mp direct_guard.2 _ member
  exact (safe.guarded_step rfl tr code
    (fun loan => direct_loans safe prior loan (by decide))).kept

def HasTranscript (mem : Heap) := ∃ id, mem (.localSlot 1) = transcriptRef id

theorem Storage.single_span (safe : Storage lib) (seen : Before lib 19 dst origin after)
    (cert : tracedInterval 19 src dst pcs = true ∧
      pcs.all (guarded keep singleLoans 19) = true)
    (allowed : reservedIn 19 keep = true) (start : inInterval pcs dst 0 = false)
    (initial : ∀ m m', Before lib 19 src origin m → Transition lib 19 src m m' → P m')
    (transcript : ∀ m, P m → HasTranscript m)
    (hold : ∀ m m', P m → Shielded true keep m m' → P m') : P after := by
  apply frame_interval seen cert.1 (by decide) start initial
  intro j m m' use prior tr earlier
  obtain ⟨_,arg⟩ := transcript m earlier
  exact hold _ _ earlier (safe.guarded_step allowed tr (List.all_eq_true.mp cert.2 _ use)
    (single_loans safe prior arg))

theorem Storage.batch_span (safe : Storage lib) (seen : Before lib 20 371 origin after)
    (initial : ∀ m m', Before lib 20 47 origin m → Transition lib 20 47 m m' → P m')
    (transcript : ∀ m, P m → HasTranscript m)
    (hold : ∀ m m', P m → Shielded true [1,7,8,46,47] m m' → P m') : P after := by
  apply frame_interval seen batch_guard.1 (by decide) (by decide) initial
  intro j m m' use prior tr earlier
  obtain ⟨_,arg⟩ := transcript m earlier
  exact hold _ _ earlier (safe.guarded_step rfl tr (List.all_eq_true.mp batch_guard.2 _ use)
    (batch_loans safe prior arg (by decide)))

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
