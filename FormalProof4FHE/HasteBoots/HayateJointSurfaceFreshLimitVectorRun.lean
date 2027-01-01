module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitVectorBudget

@[expose] public section
/-! Carry the output bound over the full execution, the Rust return move and export. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustUllbcStore (replace away root_eq)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 44000
namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps Sends Nested Before)
open Loop (overwrite Incoming uniqueFrom)
open Loop.Wiring.Prelude (Walk Transition)
variable {α S : Type} {i j k n d r size tx ℓ : Nat}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {origin mem post after taken middle : Heap} {xs rows slots : List Datum}
    {a₀ : Addr} {cell : Datum}
variable {src dst fn u v h t off : Nat}
open Parents (apart reborrow)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcRelocate (map_eq)
open Loop (outgoing outgoing_step)
variable {fuel depth s : Nat} {x y : S} {ans : Reply}
    {ev : Receipt} {p : Passage S} {ps : List (Passage S)} {pc : Option Nat}
    {rule : Nat → Heap → Nat → Prop}

def Returning : Option Nat → Heap → Nat → Prop
  | none, m, _ => SmallVector 0 m
  | some j, m, r => VectorBudget j m r

theorem vector_moved (step : Transition lib 62 9 mem after)
    (vec : mem (.localSlot 3) = .vector rows) : after (.localSlot 0) = .vector rows := by
  apply step.observed
  intro x fuel depth
  rw [←overwrite vec]
  rfl

theorem VectorMethods.finish (methods₀ : VectorMethods lib)
    (rank : Ranked lib 62 19 origin rule)
    (trace : Execution (handler lib fuel depth) lib.cleanup 62 post y pc mem x ps)
    (seen : ∀ p ∈ ps, Before lib 62 p.number origin p.mem)
    (live : ∀ j, pc = some j → rule j mem r)
    (budget : Returning pc mem r) : SmallVector 0 post := by
  induction trace generalizing r with
  | done => exact budget
  | @cons p ps valid _ ih =>
    obtain ⟨s,le,next⟩ := rank valid (seen _ List.mem_cons_self) (live _ rfl)
    refine ih (fun p h => seen p (List.mem_cons_of_mem _ h)) next ?_
    change VectorBudget p.number p.mem r at budget
    cases target : p.next with
    | some dst =>
      exact methods₀.next ⟨⟨_,_,_,valid,rfl,target,rfl,rfl⟩⟩ budget le
    | none =>
      have last := vector_return valid target
      rw [last] at budget
      obtain ⟨rows,vec,small,_⟩ := budget.2 (by decide)
      exact ⟨rows,vector_moved ⟨_,_,_,valid,last,rfl,rfl⟩ vec,by omega⟩

theorem VectorMethods.result (methods₀ : VectorMethods lib)
    (frame : Frame lib fuel depth 62 x mem xs post ans y)
    (init : DigestIter.slots.Initial (enter 62 mem xs)) :
    ∃ rows, ans.value = .vector rows ∧ rows.length ≤ 32 := by
  obtain ⟨ps,trace,_⟩ := recorded frame.ran
  have complete : SmallVector 0 post := by
    refine methods₀.finish (methods₀.iter.ready init).ranked trace ?_ (r := 32) ?_ ?_
    · intro p h
      exact (show Occurs ps p.number p from ⟨h,rfl⟩).prefix_run trace
    · intro j eq
      cases eq
      rfl
    exact ⟨le_rfl,fun h => (h rfl).elim⟩
  obtain ⟨rows,read,le⟩ := complete
  have ret := (reply_iff.mp frame.returned).1
  rw [read] at ret
  cases result : ans.value <;> rw [result] at ret <;>
    simp only [Datum.present,value,Option.some.injEq,reduceCtorEq,Datum.vector.injEq,map_eq]
      at ret
  rename_i rs
  exact ⟨rs,rfl,by rw [ret,List.length_map] at le;exact le⟩


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
