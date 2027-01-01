module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitVectorAppend

@[expose] public section
/-! Reserve one output slot at each charged digest until the corresponding push consumes it. -/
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

def VectorBudget (j : Nat) (m : Heap) (r : Nat) :=
  r ≤ 32 ∧ (j ≠ 0 → ∃ rows, m (.localSlot 3) = .vector rows ∧
    rows.length + r + (if j = 20 then 1 else 0) ≤ 32 ∧
    (j = 20 → m (.localSlot 34) = Parents.localPointer 3))

theorem VectorMethods.next (methods₀ : VectorMethods lib)
    (edge : OnEdge lib 62 src dst mem after) (budget : VectorBudget src mem r)
    (le : (if src = 19 then 1 else 0) + s ≤ r) : VectorBudget dst after s := by
  have ok := edge.allowed (by decide) vector_edges
  simp only [vectorEdge,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at ok
  obtain ⟨link,test⟩ := ok
  have maps : dst = 20 ↔ src = 19 := by
    exact ⟨fun eq => beq_iff_eq.mp (link ▸ beq_iff_eq.mpr eq),
      fun eq => beq_iff_eq.mp (link.symm ▸ beq_iff_eq.mpr eq)⟩
  have step := edge.transition
  obtain ⟨small,full⟩ := budget
  refine ⟨by omega,fun _ => ?_⟩
  by_cases loan : src = 19
  · subst src
    have atPush := maps.mpr rfl
    subst dst
    obtain ⟨rows,ret,cap,_⟩ := full (by decide)
    have addr := methods₀.loan step
    change 1 + s ≤ r at le
    exact ⟨rows,addr.1.trans ret,by rw [ite_eq_left rfl];omega,fun _ => addr.2⟩
  have notPush := mt maps.mp loan
  rw [ite_eq_right notPush]
  have last : dst = 20 → after (.localSlot 34) = Parents.localPointer 3 :=
    fun hit => (notPush hit).elim
  rcases test with ((rfl | impossible) | rfl) | ordinary
  · obtain ⟨_,_,result⟩ := pure_step (d := 3) (fn := 1703) step methods₀.empty (by decide +kernel)
    have out : _ = Datum.vector [] := (Option.some.inj result.answer).symm
    exact ⟨[],result.stored.trans out,by simp;omega,last⟩
  · contradiction
  · obtain ⟨rows,ret,cap,ptr⟩ := full (by decide)
    change rows.length + r + 1 ≤ 32 at cap
    obtain ⟨v,wrote⟩ := methods₀.extended step ret (ptr rfl)
    exact ⟨_,wrote,by rw [List.length_append,List.length_singleton];omega,last⟩
  have pass := ordinary
  simp only [vectorPass,Bool.and_eq_true,bne_iff_ne] at ordinary
  obtain ⟨rows,ret,cap,_⟩ := full ordinary.1.1.1
  have held := unchanged_import step methods₀.iter.clean (methods₀.stable _ pass) ordinary.2
  exact ⟨rows,(held.slot_eq List.mem_cons_self).trans ret,by omega,last⟩


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
