module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderKeyFrame

@[expose] public section
/-! Propagate the public setup through all accepted public wrappers and into the rotation body. -/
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

structure SetupFront (api : Surface) (packet : Datum) (k : Nat) (pub : HayateSetupBytes.Setup)
    (i : Nat) (mem : Heap) : Prop where
  base : Front api packet k i mem
  entry : i ≤ 4 → HoldsSetup true mem pub
  body : 5 ≤ i → i ≤ 7 → HoldsSetup false mem pub

theorem SetupFront.next {callee : Nat} (prev : SetupFront api packet k pub i mem)
    (safe : Foreign lib) (fixed : value push packet = packet)
    (edge : Parents.allowed i j callee = true) (step : Nested lib i j callee mem after) :
    SetupFront api packet k pub callee after := by
  refine ⟨prev.base.next edge step safe fixed,?_,?_⟩
  · intro small
    interval_cases callee
    · exact (prev.base.firstDirect (beq_iff_eq.mp edge)).elim
    · exact (prev.base.firstBatch (beq_iff_eq.mp edge)).elim
    · exact (prev.base.firstWired (beq_iff_eq.mp edge)).elim
    · simp only [Parents.allowed,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at edge
      rcases edge with ⟨rfl,rfl⟩ | bad
      · obtain ⟨_,_,_,_,ptr⟩ := prev.base.wired rfl
        obtain ⟨_,ref,data⟩ := prev.entry (by decide)
        exact passed_setup data (step.wired safe ref ptr)
      exact (prev.base.firstPrefix bad).elim
    simp only [Parents.allowed,Bool.and_eq_true,beq_iff_eq] at edge
    obtain ⟨rfl,rfl⟩ := edge
    obtain ⟨_,_,_,_,ptr⟩ := prev.base.nand rfl
    obtain ⟨_,ref,data⟩ := prev.entry (by decide)
    exact passed_setup data (step.v17 safe ref ptr)
  intro lo hi
  interval_cases callee <;>
    simp only [Parents.allowed,Bool.and_eq_true,beq_iff_eq] at edge <;>
    obtain ⟨rfl,rfl⟩ := edge
  · obtain ⟨_,_,_,_,ptr⟩ := prev.base.single rfl
    obtain ⟨_,ref,data⟩ := prev.entry (by decide)
    exact passed_setup (front := false) data (step.v16 safe ref ptr)
  · obtain ⟨_,⟨_,_,_,ptr⟩,bounds⟩ := prev.base.batch rfl
    obtain ⟨_,ref,data⟩ := prev.entry (by decide)
    exact passed_setup (front := false) data (step.batch16 safe ref ptr bounds).1
  obtain ⟨_,_,_,_,ptr⟩ := prev.base.general rfl
  obtain ⟨_,ref,data⟩ := prev.entry (by decide)
  exact passed_setup (front := false) data (step.general safe ref ptr)

def SetupStart (entry : Input α S) (pub : HayateSetupBytes.Setup) :=
  FullSetup (Port.entered entry.api entry.gates entry.heap) (mainAddress (atCell 7)) pub

theorem KeyOrigin.full_setup (init : KeyOrigin lib entry packet k) (data : SetupStart entry pub)
    (seen : Reach lib pick entry i x mem xs ans y a) (lo : 5 ≤ i) (hi : i ≤ 7) :
    HoldsSetup false (enter i mem xs) pub := by
  have start : SetupFront entry.api packet k pub entry.api.id
      (Port.entered entry.api entry.gates entry.heap) := by
    refine ⟨init.seed.front,fun _ => ⟨atCell 7,by cases entry.api <;> rfl,data⟩,?_⟩
    have small : entry.api.id ≤ 4 := by cases entry.api <;> decide
    intro lower
    omega
  exact (Parents.invariant (P := SetupFront entry.api packet k pub) start
    (fun _ _ _ _ _ _ edge step prev => prev.next init.host.foreign init.fixed edge step)
    seen).2.body lo hi

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
