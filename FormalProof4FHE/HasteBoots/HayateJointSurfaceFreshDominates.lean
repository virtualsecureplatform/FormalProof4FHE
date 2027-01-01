module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshProfileGuard

@[expose] public section
/-! Locate a required checkpoint even when paths to a later site contain loops. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustMir (Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open HayateRustEntry (Entry)
open HayateRustAccepted (Surface)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
variable {α S : Type} {i j n k l dst fuel depth : Nat} {a : Call α}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S} {s : Surface}
    {x y : S} {mem post first after : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {v : Entry}
open Parents (Before)
open Loop (Incoming uniqueFrom)
open Loop.Wiring.Prelude (Transition)
variable {back : Incoming}
open Loop.Wiring.Prelude (Walk rotPrior rotPath_ok prePrior prePath_ok Methods Radix Other)
open Loop (outgoing Word signal same_value unequal)
open Parents (VectorAt finalRows)
open Loop.Wiring (Wired)
open HayateRustUllbcHeap renaming Address → Addr
variable {radix : Radix} {other : Other} {zone : Nat → Bool} {prev : Nat}
    {ty d slot : Nat} {ptr : Addr} {keep : List Nat}
def cuts (i j : Nat) (zone : Nat → Bool) :=
  (methods i).blocks.all fun b => b.number == j ||
    (outgoing (methods i) b).all (Parents.closedEdge zone b.number)

theorem checkpoint (prior : Before lib i dst mem after)
    (cert : cuts i j zone = true) (top : i < count)
    (start : zone 0 = false) (stop : zone dst = true) :
    ∃ m, Before lib i j mem m := by
  obtain ⟨_,_,_,_,_,ps,_,run,init,p,tail,eq,rfl,idx,rfl⟩ := prior
  clear idx
  induction init using List.reverseRecOn generalizing p tail with
  | nil =>
    subst ps
    have pos := Option.some.inj (Loop.begins run).1
    rw [←pos,start] at stop
    contradiction
  | append_singleton pre q ih =>
    rw [List.append_assoc] at eq
    obtain ⟨valid,more⟩ := Loop.at_tail (pre := pre) run eq
    have next := (Loop.begins more).1
    have num := (MachineCode.number valid.hit).symm.trans valid.aligned.number
    have ok := List.all_eq_true.mp cert q.code (List.mem_of_find?_eq_some valid.project)
    rw [←num,Bool.or_eq_true,beq_iff_eq] at ok
    rcases ok with same | test
    · exact ⟨q.mem,_,_,_,_,_,_,_,run,pre,q,p::tail,eq,same,rfl,rfl⟩
    have move := Loop.outgoing_step valid top (by rw [next];simp)
    rw [next] at move
    have older := List.all_eq_true.mp test _ move
    apply ih q (p::tail) eq
    simpa only [nextPC,Parents.closedEdge,stop,Bool.not_true,Bool.false_or] using older

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
