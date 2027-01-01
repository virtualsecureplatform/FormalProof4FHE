module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLayoutKept

@[expose] public section
/-! Recover the preceding boundary passage and preserved memory across loops of arbitrary length. -/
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
variable {rosters : RosterMethods} {site : BatchSite} {base : Heap}
open Loop.Wiring.Scratch (unchanged)
variable {zone : Nat → Bool} {dst : Nat} {pcs : List Nat}
def inInterval (pcs : List Nat) (dst n : Nat) := n == dst || pcs.contains n

def intervalEdge (pcs : List Nat) (dst src : Nat) : Nat → Bool
  | 0 => true
  | n+1 => !inInterval pcs dst n || pcs.contains src

def tracedInterval (i j dst : Nat) (pcs : List Nat) :=
  (methods i).blocks.all fun b => b.number == j ||
    (Loop.outgoing (methods i) b).all (intervalEdge pcs dst b.number)

theorem retained_interval
    (run : Execution (handler lib fuel depth) lib.cleanup i post y (some 0) base x ps)
    (prior : Occurs ps dst p)
    (cert : tracedInterval i j dst pcs = true) (top : i < count)
    (start : inInterval pcs dst 0 = false)
    (step : ∀ n m m', n ∈ pcs → Transition lib i n m m' → Loop.Wiring.Kept keep m m') :
    ∃ q n, Occurs ps j q ∧ q.next = some n ∧ inInterval pcs dst n = true ∧
      Loop.Wiring.Kept keep q.after p.mem := by
  have stop : inInterval pcs dst p.number = true := by simp [inInterval,prior.pc]
  obtain ⟨init,tail,eq⟩ := List.mem_iff_append.mp prior.member
  clear prior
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
    have num := (MachineCode.number valid.hit).symm.trans valid.aligned.number
    have ok := List.all_eq_true.mp cert q.code (List.mem_of_find?_eq_some valid.project)
    rw [←num,Bool.or_eq_true,beq_iff_eq] at ok
    rcases ok with same | test
    · exact ⟨q,_,⟨List.mem_iff_append.mpr ⟨pre,p::tail,eq⟩,same⟩,next,stop,
        by rw [heap]; exact unchanged ..⟩
    have move := Loop.outgoing_step valid top (by rw [next];simp)
    rw [next] at move
    have older := List.all_eq_true.mp test _ move
    have yes : q.number ∈ pcs := by
      simpa [nextPC,intervalEdge,stop] using older
    have earlier : inInterval pcs dst q.number = true := by simp [inInterval,yes]
    obtain ⟨r,n,seen,edge,inside,saved⟩ := ih (p := q) (tail := p::tail) earlier eq
    exact ⟨r,n,seen,edge,inside,saved.trans (step _ _ _ yes
      ⟨q,fuel,depth,valid,rfl,rfl,heap⟩)⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
