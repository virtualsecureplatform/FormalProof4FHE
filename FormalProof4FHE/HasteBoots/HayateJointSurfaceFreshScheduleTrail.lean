module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBorrowed

@[expose] public section
/-! Recover the particular five-step schedule invocation preceding a wrapper on the same execution. -/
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
def ScheduleSite.next (s : ScheduleSite) := s.extra.getD s.path.forward

def ScheduleSite.Last (s : ScheduleSite) (lib : Imports S) (mem after : Heap) :=
  (s.extra = none ∧ mem = after) ∨
    ∃ j, s.extra = some j ∧ Transition lib s.path.method j mem after

theorem ScheduleSite.last_step
    (run : Execution (handler lib fuel depth) lib.cleanup s.path.method post y (some 0) mem x ps)
    (seen : Occurs ps s.path.forward p) :
    ∃ q, Occurs ps s.next q ∧ s.Last lib q.mem p.mem := by
  cases eq : s.extra with
  | none =>
    have same : s.next = s.path.forward := by rw [next,eq]; rfl
    exact ⟨p,same.symm ▸ seen,Or.inl ⟨eq,rfl⟩⟩
  | some j =>
    obtain ⟨q,prev,heap,_⟩ := seen.previous (j := j) run (schedule_previous s)
      (by cases s <;> decide) (by cases s <;> decide) (by cases s <;> cases eq <;> rfl)
    refine ⟨q,?_,Or.inr ⟨j,eq,?_⟩⟩
    · rw [next,eq]
      exact prev
    rw [←heap]
    exact prev.move run

theorem ScheduleSite.trail
    (run : Execution (handler lib fuel depth) lib.cleanup s.path.method post y (some 0) mem x ps)
    (seen : Occurs ps s.path.forward p) :
    ∃ q, Occurs ps s.path.check q ∧ ∃ a b c d,
      s.Steps lib q.mem q.after a b c d ∧ s.Last lib d p.mem := by
  obtain ⟨r,later,last⟩ := s.last_step run seen
  have cert := schedule_previous s
  have top : s.path.method < count := by cases s <;> decide
  obtain ⟨u,p₅,hu,_⟩ := later.previous (j := s.path.extract) run cert top
    (by cases s <;> decide) (by cases s <;> rfl)
  obtain ⟨m,p₄,hm,_⟩ := p₅.previous (j := s.path.inspect) run cert top
    (by cases s <;> decide) (by cases s <;> rfl)
  obtain ⟨w,p₃,hw,_⟩ := p₄.previous (j := s.path.branch) run cert top
    (by cases s <;> decide) (by cases s <;> rfl)
  obtain ⟨v,p₂,hv,_⟩ := p₃.previous (j := s.path.adjust) run cert top
    (by cases s <;> decide) (by cases s <;> rfl)
  obtain ⟨q,p₁,hq,_⟩ := p₂.previous (j := s.path.check) run cert top
    (by cases s <;> decide) (by cases s <;> rfl)
  refine ⟨q,p₁,w.mem,m.mem,u.mem,r.mem,⟨p₁.move run,?_,?_,?_,?_⟩,last⟩
  · rw [hq,←hv]
    exact p₂.move run
  · rw [←hw]
    exact p₃.move run
  · rw [←hm]
    exact p₄.move run
  · rw [←hu]
    exact p₅.move run

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
