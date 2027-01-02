module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderKeyBinder

@[expose] public section
/-! Resolve the exact public key reference in all five transcript tuples. -/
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

def SetupField (bucket taken : Heap) (pub : HayateSetupBytes.Setup) : HeaderSite → Prop
  | .direct => HeaderValue bucket taken 109 (keyCell pub)
  | .fused => HeaderValue bucket taken 157 (keyCell pub)
  | .prefixed => HeaderValue bucket taken 178 (keyCell pub)
  | .single => HeaderValue bucket taken 60 (switchCell pub.2.2)
  | .batched => HeaderValue bucket taken 229 (switchCell pub.2.2)

theorem KeyOrigin.rotation_key (init : KeyOrigin lib entry packet k)
    (std : PreludeMethods lib radix other) (base : SetupStart entry pub)
    (reached : ReachedTuple lib pick entry (headerSite true v) mem bucket taken) :
    SetupField bucket taken pub (headerSite true v) := by
  obtain ⟨_,_,_,_,_,_,reach,prior,at₀,held⟩ := reached
  have site : (headerSite true v).site = (role true v,headerPC true v) := by cases v <;> rfl
  rw [site] at reach prior
  have key := init.full_setup base reach (by cases v <;> decide) (by cases v <;> decide)
  have value := staged_key (v := v) std init key prior at₀ held
  cases v <;> exact value

theorem KeyOrigin.single_key (init : KeyOrigin lib entry packet k)
    (std : PreludeMethods lib radix other) (base : SetupStart entry pub)
    (reached : ReachedTuple lib pick entry .single mem bucket taken) :
    SetupField bucket taken pub .single := by
  obtain ⟨_,_,_,_,_,_,reach,prior,at₀,held⟩ := reached
  obtain ⟨_,_,_,_,_,_,parent,call⟩ := binder_parent reach
  obtain ⟨p,slot,out,loan⟩ := init.storage.binder_key
    (init.switch_setup (solo := true) base parent) call
  have stable := binder_held std prior
  have ref : bucket (.localSlot 60) = .pointer p none := by
    refine at₀.extract (lo := 21) (len := 1) ((stable.slot_eq (by decide)).trans slot) rfl ?_
    intro m live
    rw [←overwrite live]
    rfl
  rw [SetupField,HeaderValue,ref]
  exact (held.load out).trans ((stable.load out).trans loan)

theorem KeyOrigin.batched_key (init : KeyOrigin lib entry packet k)
    (base : SetupStart entry pub)
    (reached : ReachedTuple lib pick entry .batched mem bucket taken) :
    SetupField bucket taken pub .batched := by
  obtain ⟨_,_,_,_,_,_,reach,prior,at₀,held⟩ := reached
  have start := (init.frame (solo := false) reach nofun).1
  have loan := init.switch_setup (solo := false) base reach
  obtain ⟨p,slot,secure,load⟩ := loan.saved (init.storage.batch_setup start.transcript prior)
  have ref : bucket (.localSlot 229) = .pointer p none := by
    refine at₀.extract (lo := 26) (len := 1) slot rfl ?_
    intro m live
    rw [←overwrite live]
    rfl
  rw [SetupField,HeaderValue,ref]
  exact (held.load secure.outer).trans load

theorem KeyOrigin.header_key (init : KeyOrigin lib entry packet k)
    (std : PreludeMethods lib radix other) (base : SetupStart entry pub)
    (reached : ReachedTuple lib pick entry (headerSite b v) mem bucket taken) :
    SetupField bucket taken pub (headerSite b v) := by
  cases b
  · cases v
    · exact init.single_key std base reached
    · exact init.batched_key base reached
    exact init.batched_key base reached
  exact init.rotation_key std base reached

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
