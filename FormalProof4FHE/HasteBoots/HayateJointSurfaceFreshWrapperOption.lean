module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshWrapperSlices

@[expose] public section
/-! Trace the creation of None and Some at the plain and Lift wrapper sites. -/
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

def layoutArg (lift : Bool) (mem : Heap) : Datum :=
  if lift then .data 353 (some 1) [mem (.localSlot 5)] else .data 353 (some 0) []

theorem lift_source (ops : Locals liftEntry.id 0 mem middle) :
    ∃ ptr n, mem (.localSlot 5) = .pointer ptr (some n) := by
  exact slice_input (lo := 11) (len := 2) (last := 11) (dst := 12)
    (sTy := 21343) (rTy := 7898) (mTy := 533) (tTy := 21495) ops rfl rfl

theorem wrapper_option (sent : PreparedAt (deferredEntry lift) 0 mem middle ev) :
    ev.request.values[4]? = some (layoutArg lift mem) := by
  cases lift
  · rw [sent.moved 4 10 rfl]
    apply congrArg some
    apply sent.ops.extract (lo := 10) (len := 1) (src := 5) rfl rfl
    exact fun _ _ => rfl
  rw [sent.moved 4 11 rfl]
  obtain ⟨a,n,arg⟩ := lift_source sent.ops
  apply congrArg some
  unfold layoutArg
  rw [arg]
  apply sent.ops.extract (lo := 11) (len := 2) arg rfl
  intro m ptr
  change (localSteps [reborrow 5 12 21343 7898 533 21495,
      .assign (.slot 11 21268) (.aggregate (.data 353 (some 1)) [(.move (.slot 12 21495))])] m).bind
      (fun u => some (u (.localSlot 11))) = _
  have h : borrow m (.deref (.slot 5 21343) 7898) (.copy (.metadata (.slot 5 21343) 533)) =
      some (.pointer a (some n),m) := by
    simp only [borrow,address,Option.bind_eq_bind,Option.bind_some,Addr.load,ptr,
      Datum.present,Datum.target,take,operand,HayateRustUllbcHeap.read,pure,Datum.metadata,
      ite_eq_left (le_refl n)]
  simp only [localSteps,reborrow,step,MachineCode.evaluate,h,Option.bind_eq_bind,
    Option.bind_some]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
