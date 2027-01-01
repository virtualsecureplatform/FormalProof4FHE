module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitArgRows

@[expose] public section
/-! Carry a heap predicate over arbitrary intervening control flow from a required producer. -/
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

open HayateRustMir (events)
open HayateRustSimulation (events_append)
open HayateRustUllbcHeap (Root)
open Loop (outgoing outgoing_step)
open Erasure (State)
variable {T : Type} {l limit remaining : Nat} {D : Type} {mark : D} {pc : Option Nat}
    {ps₀ : List (Passage S)} {rule : Nat → Heap → Nat → Prop}
    {origin : Heap} {machine : Imports (State α T)} {point : Decode α (State α T)}
    {input : Input α (State α T)}
variable {start stop : State α T} {path : List (Passage (State α T))}
    {dst src : Nat}
variable {g : DigestLoop} {part part' : LoopPart}
variable {v₀ : LoopBound} {s₀ : Nat}
open Parents (mutableAt)
open Loop.Wiring.Scratch (plainStep resultMem)
open Loop.Wiring (Wired)
open Loop (quiet_frame producer)
open HayateRustUllbcEffects (Change effects)
open HayateRustUllbcStore (away replace root_eq)
variable {r : Nat} {cs : List Change} {w : Datum}

open Loop.Wiring.Prelude (Walk)
open Parents (readPart)
variable {ℓ tx size : Nat}
open HayateRustUllbcEffects (base)
variable {f : PureFn}
open Parents (Nested)
open HayateRustUllbc (BasicBlock Invocation)
open HayateRustVerifiers (role)
variable {inv : Invocation} {bb : BasicBlock} {it : DigestIter}
    {b : Bool} {v : Entry} {api : Surface} {a₀ a₁ : Addr}
variable {rows slots : List Datum} {cell cfg : Datum} {root : Root} {pcs : List Nat}

theorem interval_fact {F : Heap → Prop} (seen : Before lib i dst origin mem)
    (closed : tracedInterval i src dst pcs = true) (top : i < count)
    (start : inInterval pcs dst 0 = false)
    (first : ∀ m t, Before lib i src origin m → Transition lib i src m t → F t)
    (step : ∀ j m t, j ∈ pcs → Before lib i j origin m →
      F m → Transition lib i j m t → F t) : F mem := by
  obtain ⟨fuel,depth,_,_,_,ps,_,run,init,p,tail,eq,pos,idx,rfl⟩ := seen
  have last : inInterval pcs dst p.number = true := by simp [inInterval,pos]
  clear pos idx
  induction init using List.reverseRecOn generalizing p tail with
  | nil =>
    subst ps
    rw [←Option.some.inj (Loop.begins run).1,start] at last
    contradiction
  | append_singleton pre q ih =>
    rw [List.append_assoc] at eq
    obtain ⟨valid,more⟩ := Loop.at_tail (pre := pre) run eq
    obtain ⟨next,heap,_⟩ := Loop.begins more
    have prior := (show Occurs ps q.number q from
      ⟨List.mem_iff_append.mpr ⟨pre,p::tail,eq⟩,rfl⟩).prefix_run run
    have tr : Transition lib i q.number q.mem p.mem :=
      ⟨q,fuel,depth,valid,rfl,rfl,heap⟩
    have num := (MachineCode.number valid.hit).symm.trans valid.aligned.number
    have ok := List.all_eq_true.mp closed q.code (List.mem_of_find?_eq_some valid.project)
    rw [←num,Bool.or_eq_true,beq_iff_eq] at ok
    rcases ok with same | test
    · subst src
      exact first _ _ prior tr
    have move := Loop.outgoing_step valid top (by rw [next]; simp)
    rw [next] at move
    have older := List.all_eq_true.mp test _ move
    have yes : q.number ∈ pcs := by simpa [nextPC,intervalEdge,last] using older
    exact step _ _ _ yes prior (ih (p := q) (tail := p::tail) eq (by simp [inInterval,yes])) tr

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
