module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBorrowStage

@[expose] public section
/-! Reconstruct the two or three consecutive Vec dereferences ending at the consuming call. -/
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
def BorrowSite.next (bs : BorrowSite) := bs.path.layouts.getD bs.path.consume

def BorrowSite.Last (bs : BorrowSite) (lib : Imports S) (mem after : Heap) :=
  (bs.path.layouts = none ∧ mem = after) ∨
    ∃ j, bs.path.layouts = some j ∧ Transition lib bs.path.method j mem after

structure BorrowSite.Trail (bs : BorrowSite) (lib : Imports S)
    (mem m₁ m₂ after : Heap) : Prop where
  roots : Transition lib bs.path.method bs.path.borrow mem m₁
  stages : Transition lib bs.path.method bs.path.stages m₁ m₂
  layouts : bs.Last lib m₂ after

theorem BorrowSite.last_step
    (run : Execution (handler lib fuel depth) lib.cleanup bs.path.method post y (some 0) mem x ps)
    (seen : Occurs ps bs.path.consume p) :
    ∃ q, Occurs ps bs.next q ∧ bs.Last lib q.mem p.mem := by
  cases eq : bs.path.layouts with
  | none =>
    have same : bs.next = bs.path.consume := by rw [next,eq]; rfl
    exact ⟨p,same.symm ▸ seen,Or.inl ⟨eq,rfl⟩⟩
  | some j =>
    obtain ⟨q,prev,heap,_⟩ := seen.previous (j := j) run (borrow_previous bs)
      (by cases bs <;> decide) (by cases bs <;> decide) (by cases bs <;> cases eq <;> rfl)
    refine ⟨q,?_,Or.inr ⟨j,eq,?_⟩⟩
    · rw [next,eq]
      exact prev
    rw [←heap]
    exact prev.move run

theorem BorrowSite.trail
    (run : Execution (handler lib fuel depth) lib.cleanup bs.path.method post y (some 0) mem x ps)
    (seen : Occurs ps bs.path.consume p) :
    ∃ q, Occurs ps bs.path.borrow q ∧ ∃ m, bs.Trail lib q.mem q.after m p.mem := by
  obtain ⟨r,next,last⟩ := bs.last_step run seen
  have cert := borrow_previous bs
  have top : bs.path.method < count := by cases bs <;> decide
  obtain ⟨t,stage,after,_⟩ := next.previous (j := bs.path.stages) run cert top
    (by cases bs <;> decide) (by cases bs <;> rfl)
  obtain ⟨q,root,first,_⟩ := stage.previous (j := bs.path.borrow) run cert top
    (by cases bs <;> decide) (by cases bs <;> rfl)
  refine ⟨q,root,r.mem,root.move run,?_,last⟩
  rw [first,←after]
  exact stage.move run

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
