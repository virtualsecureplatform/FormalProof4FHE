module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTranscriptSwitch

@[expose] public section
/-! Induct over the executed prefix from a mandatory block through arbitrary loops. -/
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
theorem Occurs.prefix_run (seen : Occurs ps j p)
    (run : Execution (handler lib fuel depth) lib.cleanup i post y (some 0) origin x ps) :
    Before lib i j origin p.mem := by
  obtain ⟨pre,tail,path⟩ := List.mem_iff_append.mp seen.member
  exact ⟨_,_,_,_,_,_,indexAt (countWith i) pre,run,pre,p,tail,path,seen.pc,rfl,rfl⟩

theorem frame_inside
    (seen : Before lib i j origin after) (point : inInterval pcs dst j = true)
    (cert : tracedInterval i src dst pcs = true) (top : i < count)
    (start : inInterval pcs dst 0 = false)
    (initial : ∀ m m', Before lib i src origin m → Transition lib i src m m' → P m')
    (step : ∀ n m m', n ∈ pcs → Before lib i n origin m →
      Transition lib i n m m' → P m → P m') : P after := by
  obtain ⟨fuel,depth,post,y,x,ps,_,run,init,p,tail,eq,pc,idx,rfl⟩ := seen
  have stop : inInterval pcs dst p.number = true := by rwa [pc]
  clear pc idx
  induction init using List.reverseRecOn generalizing p tail with
  | nil =>
    subst ps
    have pos := Option.some.inj (Loop.begins run).1
    rw [←pos,start] at stop
    contradiction
  | append_singleton pre q ih =>
    rw [List.append_assoc] at eq
    obtain ⟨valid,more⟩ := Loop.at_tail (pre := pre) run eq
    obtain ⟨next,heap,_⟩ := Loop.begins more
    have here : Before lib i q.number origin q.mem :=
      ⟨_,_,_,_,_,_,indexAt (countWith i) pre,run,pre,q,p::tail,eq,rfl,rfl,rfl⟩
    have tr : Transition lib i q.number q.mem p.mem := ⟨q,fuel,depth,valid,rfl,rfl,heap⟩
    have num := (MachineCode.number valid.hit).symm.trans valid.aligned.number
    have ok := List.all_eq_true.mp cert q.code (List.mem_of_find?_eq_some valid.project)
    rw [←num,Bool.or_eq_true,beq_iff_eq] at ok
    rcases ok with same | test
    · rw [same] at here tr
      exact initial _ _ here tr
    have move := Loop.outgoing_step valid top (by rw [next];simp)
    rw [next] at move
    have older := List.all_eq_true.mp test _ move
    have yes : q.number ∈ pcs := by
      simpa [nextPC,intervalEdge,stop] using older
    have earlier : inInterval pcs dst q.number = true := by simp [inInterval,yes]
    exact step _ _ _ yes here tr (ih (p := q) (tail := p::tail) eq earlier)

theorem frame_interval
    (seen : Before lib i dst origin after)
    (cert : tracedInterval i src dst pcs = true) (top : i < count)
    (start : inInterval pcs dst 0 = false)
    (initial : ∀ m m', Before lib i src origin m → Transition lib i src m m' → P m')
    (step : ∀ n m m', n ∈ pcs → Before lib i n origin m →
      Transition lib i n m m' → P m → P m') : P after :=
  frame_inside seen (by simp [inInterval]) cert top start initial step

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
