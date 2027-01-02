module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderKeyPaths

@[expose] public section
/-! Keep the setup and normalized statements live from the context call until tuple assembly. -/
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
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
open HayateRustUllbcHeap (operand)
open HayateRustUllbcStore (replace root_eq)
variable {src dst tmp off ty ty' : Nat} {place : Place}
open Loop.Wiring.Prelude (Radix GateSlice)
open Loop (indexAt countWith)
open Parents (Main rotation switching Front)
variable {solo : Bool} {packet : Datum} {radix : Radix} {other : Other}
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Parents (mainAddress switchAddress atCell Pass)
open NativeRootMessage (Digest)
open HayateRustUllbcHeap (Root)
open HayateSetupBytes (Roots Switching)
variable {front : Bool} {pub : HayateSetupBytes.Setup} {sw : Switching}
    {ren : Root → Root} {bucket : Heap} {fields₀ : HeaderData}
open Parents (localPointer transfer Slicing)
variable {pre : Bool} {m₀ : Heap}
open Loop.Wiring.Scratch (operation locals_kept)
open Loop.Wiring.Prelude (leavesSafe safe_leave)
variable {pcs : List Nat} {m mid : Heap} {ev₀ : Receipt} {h : HeaderSite}

theorem context_held (std : PreludeMethods lib radix other)
    (prior : Before lib (role true v) (headerPC true v) origin mem)
    (at₀ : ToHeader (headerSite true v) mem bucket) :
    ∃ m mid, Before lib (role true v) (contextPC v) origin m ∧
      Locals (role true v) (contextPC v) m mid ∧
      Loop.Wiring.Kept (stagedSlots v) mid bucket := by
  have steps := safe_context v
  unfold safeContext at steps
  obtain ⟨earlier,final⟩ := Bool.and_eq_true_iff.mp steps
  obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp earlier
  obtain ⟨m,seen,path⟩ := prior.segment (pcs := contextPC v :: contextTail v)
    (srcPC := contextPC v) (header_unique _ (by cases v <;> decide)) (by cases v <;> decide)
    (by cases v <;> rfl)
  obtain ⟨_,step,later⟩ := path.uncons
  obtain ⟨p,fuel,depth,valid,num,rfl,rfl⟩ := step
  have hit := valid.hit
  rw [num] at hit
  have held := at₀.kept (keep := stagedSlots v) (by
    rw [show (headerSite true v).site = (role true v,headerPC true v) by cases v <;> rfl]
    exact final)
  refine ⟨_,_,seen,⟨_,hit,valid.localRun⟩,?_⟩
  simp only [hit,Option.any_some] at first
  rw [←num] at first
  exact (safe_leave std.safe first valid.called valid.leaves).trans
    ((later.kept std.safe rest).trans held)

def keyCopy : Entry → Nat
  | .direct16 => 19
  | .batch => 24
  | .general17 => 26

theorem staged_key (std : PreludeMethods lib radix other) (init : KeyOrigin lib entry packet k)
    (initial : HoldsSetup false origin pub)
    (prior : Before lib (role true v) (headerPC true v) origin mem)
    (at₀ : ToHeader (headerSite true v) mem bucket)
    (kept : Loop.Wiring.Kept keep mem taken) :
    HeaderValue bucket taken (stagedKey v) (keyCell pub) := by
  obtain ⟨_,mid,before,ops,stable⟩ := context_held std prior at₀
  obtain ⟨p,ref,key⟩ := initial
  have first := rotation_saved init.storage init.host before (by cases v <;> decide +kernel)
  have last := rotation_saved init.storage init.host prior (by cases v <;> decide +kernel)
  have saved := (key.preserved last).kept kept
  have slot : mid (.localSlot (stagedKey v)) = .pointer p none := by
    refine ops.extract (lo := keyCopy v) (len := 1) (first.setup.trans ref)
      (by cases v <;> rfl) ?_
    intro m live
    rw [←overwrite live]
    cases v <;> rfl
  rw [HeaderValue,stable.slot_eq (show stagedKey v ∈ stagedSlots v by cases v <;> decide),slot]
  exact saved.load

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
