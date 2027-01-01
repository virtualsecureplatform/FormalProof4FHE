module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRootTransfer

@[expose] public section
/-! Record the stage vector and the checker and wrapper loans on the five scheduled paths. -/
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
variable {idx : Nat} {w : Heap}
structure StagePath where
  vector : Nat
  viewTy : Nat
  argTy : Nat
  last : Nat
  lastTy : Nat
  wrapperTy : Nat

def ScheduleSite.stages : ScheduleSite → StagePath
  | .direct => ⟨299,7968,7967,0,8011,8010⟩
  | .fused => ⟨400,11724,11723,21,11699,11754⟩
  | .prefixed => ⟨560,24350,24349,21,24325,24379⟩
  | .singleKey => ⟨295,32459,32458,0,32492,32491⟩
  | .batchKey => ⟨469,41957,41956,16,24349,24396⟩

def ScheduleSite.stageArg (s : ScheduleSite) := s.borrow.path.view + 3
def ScheduleSite.stageView (s : ScheduleSite) := s.borrow.path.view + 4
def ScheduleSite.stageSlot (s : ScheduleSite) := s.loan.slot + 1
def ScheduleSite.stageFrom (s : ScheduleSite) :=
  if s.extra.isSome then s.loan.slot + 2 else s.path.roots + 1

def ScheduleSite.stageRef (s : ScheduleSite) (rows : List Datum) : SliceRef :=
  ⟨.root (.localSlot s.stages.vector),rows.length⟩

theorem local_slice (src : mem (.localSlot d) = .vector rows) :
    borrowSlice mem (.pointer (.root (.localSlot d)) (some rows.length)) = some rows := by
  simp only [borrowSlice,Addr.load,src,Datum.present,Datum.elements,Option.bind_eq_bind,
    Option.bind_some,ite_true,le_refl,List.take_length]

theorem stage_borrow (send : PureStep i j d derefVec mem after middle ev)
    (loan : ev.request.values[0]? = some (.pointer (.root (.localSlot idx)) none))
    (safe : keeps [idx] i j = true) (diff : d ≠ idx) :
    ∃ rows, mem (.localSlot idx) = .vector rows ∧ after (.localSlot idx) = .vector rows ∧
      after (.localSlot d) = .pointer (.root (.localSlot idx)) (some rows.length) := by
  obtain ⟨rs,atCall,ret⟩ := deref_local send.answer loan
  have before := ((send.saved _ safe).slot_eq (List.mem_singleton_self idx)).symm.trans atCall
  have saved := send.kept safe (by simpa using diff)
  exact ⟨rs,before,(saved.slot_eq (List.mem_singleton_self idx)).trans before,
    send.stored.trans ret⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
