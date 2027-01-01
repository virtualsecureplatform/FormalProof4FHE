module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowRelay

@[expose] public section
/-! Induct up to the outgoing borrow without executing the terminal call. -/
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
def rowRegion (i dst : Nat) :=
  (methods i).blocks.all fun b =>
    (Loop.outgoing (methods i) b).all (intervalEdge (rowPrior i) dst b.number)

theorem row_history {F : Heap → Prop}
    (seen : Before lib i j origin after) (point : inInterval (rowPrior i) dst j = true)
    (closed : rowRegion i dst = true) (top : i < count)
    (start : F origin) (step : ∀ j m₀ m₁, j ∈ rowPrior i → Parents.History lib i j origin m₀ F →
      F m₀ → Transition lib i j m₀ m₁ → F m₁) : Parents.History lib i j origin after F := by
  obtain ⟨fuel,depth,post,y,x,ps,_,run,init,p,tail,eq,rfl,idx,rfl⟩ := seen
  clear idx
  suffices F p.mem ∧ ∀ q ∈ init, F q.mem from
    ⟨_,_,_,_,_,_,init,p,tail,run,eq,rfl,rfl,this⟩
  induction init using List.reverseRecOn generalizing p tail with
  | nil =>
    subst ps
    rw [←(Loop.begins run).2.1]
    exact ⟨start,by simp⟩
  | append_singleton pre q ih =>
    rw [List.append_assoc] at eq
    obtain ⟨valid,moreSteps⟩ := Loop.at_tail (pre := pre) run eq
    obtain ⟨next,heap,_⟩ := Loop.begins moreSteps
    have num := (MachineCode.number valid.hit).symm.trans valid.aligned.number
    have move := Loop.outgoing_step valid top (by rw [next];simp)
    rw [next] at move
    have check := List.all_eq_true.mp
      (List.all_eq_true.mp closed q.code (List.mem_of_find?_eq_some valid.project)) _ move
    have prior : q.number ∈ rowPrior i := by
      simpa [nextPC,intervalEdge,point,←num] using check
    obtain ⟨last,all⟩ := ih (p := q) (tail := p::tail) eq (by simp [inInterval,prior])
    refine ⟨step q.number q.mem p.mem prior
      ⟨_,_,_,_,_,_,pre,q,p::tail,run,eq,rfl,rfl,last,all⟩ last
      ⟨q,fuel,depth,valid,rfl,rfl,heap⟩,?_⟩
    intro z h
    rcases List.mem_append.mp h with prev | same
    · exact all z prev
    cases List.mem_singleton.mp same
    exact last

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
