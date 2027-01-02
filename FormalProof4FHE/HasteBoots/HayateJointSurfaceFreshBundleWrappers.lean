module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBundleRows

@[expose] public section
/-! Follow the main profile role through both wrappers on the wired path. -/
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
open Parents (Nested ambient outer_push Foreign Existing walk_kept retain)
open Loop.Wiring.Prelude (Walk Other)
open HayateRustUllbcEffects (base)
variable {a₀ a₁ : Addr} {origin : Heap} {api : Surface} {ℓ : Nat} {num : Option Nat}
variable {prop₀ : BundleFact}

set_option maxHeartbeats 29000000 in
theorem BundleFact.wired (data : prop₀.input mem) (safe : Foreign lib)
    (call : Nested lib 2 14 3 mem after) : prop₀.input after := by
  obtain ⟨addr,ref,rows⟩ := data
  obtain ⟨endMem,prior,sent⟩ := call
  have walk := prior.wired_path
  rw [show Parents.wiringPath = [0,2,4,6,7] ++ [10] from rfl] at walk
  obtain ⟨before,front,rest⟩ := walk.split
  have saved := walk_kept (keep := [1]) front safe (by decide +kernel)
  have held := retain (keep := []) rest.single safe rfl
  obtain ⟨blockEnd,first,kept⟩ := Parents.transfer (keep := [19]) rest.single safe rfl
  have input : blockEnd (.localSlot 19) = .pointer addr none := by
    apply first.extract (lo := 4) (len := 1) ((saved.slot_eq (by decide)).trans ref) rfl
    intro m live
    rw [←overwrite live]
    rfl
  obtain ⟨mid,t,ys,body,quiet,out,args⟩ := sent.unpack (keep := []) rfl
  have field := ((body.kept (keep := [19]) rfl).slot_eq (by decide)).trans
    ((kept.slot_eq (by decide)).trans input)
  have copy : ambient 3 mem after :=
    ⟨t,ys,((saved.thin (by simp)).trans held).trans quiet,out⟩
  exact ⟨migrate push addr,(args 0 19 rfl).trans (congrArg (value push) field),prop₀.enter rows copy⟩

set_option maxHeartbeats 29000000 in
theorem BundleFact.v17 (data : prop₀.input mem) (safe : Foreign lib)
    (call : Nested lib 3 12 4 mem after) : prop₀.input after := by
  obtain ⟨addr,ref,rows⟩ := data
  obtain ⟨endMem,prior,sent⟩ := call
  have walk := prior.v17_path
  rw [show Parents.nandPath = [0,2,4,5] ++ [8] from rfl] at walk
  obtain ⟨before,front,rest⟩ := walk.split
  have saved := walk_kept (keep := [1]) front safe (by decide +kernel)
  have held := retain (keep := []) rest.single safe rfl
  obtain ⟨blockEnd,first,kept⟩ := Parents.transfer (keep := [15]) rest.single safe rfl
  have input : blockEnd (.localSlot 15) = .pointer addr none := by
    apply first.extract (lo := 2) (len := 1) ((saved.slot_eq (by decide)).trans ref) rfl
    intro m live
    rw [←overwrite live]
    rfl
  obtain ⟨mid,t,ys,body,quiet,out,args⟩ := sent.unpack (keep := []) rfl
  have field := ((body.kept (keep := [15]) rfl).slot_eq (by decide)).trans
    ((kept.slot_eq (by decide)).trans input)
  have copy : ambient 4 mem after :=
    ⟨t,ys,((saved.thin (by simp)).trans held).trans quiet,out⟩
  exact ⟨migrate push addr,(args 0 15 rfl).trans (congrArg (value push) field),prop₀.enter rows copy⟩

theorem BundleRows.wired (data : BundleRows mem num) (safe : Foreign lib)
    (call : Nested lib 2 14 3 mem after) : BundleRows after num :=
  BundleFact.wired (prop₀ := rowFact num) data safe call

theorem BundleRows.v17 (data : BundleRows mem num) (safe : Foreign lib)
    (call : Nested lib 3 12 4 mem after) : BundleRows after num :=
  BundleFact.v17 (prop₀ := rowFact num) data safe call

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
