module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshWrapperBorrow

@[expose] public section
/-! Both projected wrappers forward root and stage slices in order with the same pointer metadata. -/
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
open Parents (apart reborrow)
open HayateRustUllbcRvalue (borrow)
open HayateRustUllbcMove (take)
open HayateRustUllbcHeap (address operand)
open Loop.Wiring.Scratch (splitSteps)
variable {lo len src dst sTy rTy mTy tTy : Nat}

theorem PreparedAt.slice {lo src dst sTy rTy mTy tTy : Nat}
    (sent : PreparedAt i j mem middle ev)
    (moved : carries i j n dst = true) (safe : apart i j lo 1 src dst = true)
    (instruction : (source i j).map (fun b => (b.body.drop lo).take 1) =
      some [reborrow src dst sTy rTy mTy tTy]) :
    ev.request.values[n]? = some (mem (.localSlot src)) ∧
      ∃ ptr n, mem (.localSlot src) = .pointer ptr (some n) := by
  obtain ⟨ptr,k,old,fresh⟩ := live_slice sent.ops safe instruction
  exact ⟨(sent.moved _ _ moved).trans (congrArg some (fresh.trans old.symm)),ptr,k,old⟩

theorem wrapper_roots (sent : PreparedAt (deferredEntry lift) 0 mem middle ev) :
    ev.request.values[2]? = some (mem (.localSlot 3)) ∧
      ∃ ptr n, mem (.localSlot 3) = .pointer ptr (some n) := by
  cases lift
  · exact sent.slice (lo := 6) (dst := 8) (sTy := 21254) (rTy := 21271)
      (mTy := 533) (tTy := 21261) rfl rfl rfl
  exact sent.slice (lo := 6) (dst := 9) (sTy := 21254) (rTy := 108842)
    (mTy := 533) (tTy := 21493) rfl rfl rfl

theorem wrapper_stages (sent : PreparedAt (deferredEntry lift) 0 mem middle ev) :
    ev.request.values[3]? = some (mem (.localSlot 4)) ∧
      ∃ ptr n, mem (.localSlot 4) = .pointer ptr (some n) := by
  cases lift
  · exact sent.slice (lo := 8) (dst := 9) (sTy := 21256) (rTy := 7923)
      (mTy := 533) (tTy := 21262) rfl rfl rfl
  exact sent.slice (lo := 8) (dst := 10) (sTy := 21256) (rTy := 7923)
    (mTy := 533) (tTy := 21494) rfl rfl rfl

theorem wrapper_preserved (sent : PreparedAt (deferredEntry lift) 0 mem middle ev) :
    Loop.Wiring.Kept [] mem ev.taken :=
  sent.saved [] (by cases lift <;> rfl)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
