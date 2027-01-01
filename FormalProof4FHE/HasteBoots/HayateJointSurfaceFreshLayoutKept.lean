module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLayoutRouter

@[expose] public section
/-! Check each layout helper call, local operation and argument move against the retained cells. -/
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
variable {rosters : RosterMethods} {site : BatchSite} {base : Heap}
open Loop.Wiring.Scratch (unchanged)
variable {zone : Nat → Bool} {dst : Nat} {pcs : List Nat}
def layoutClear (keep : List Nat) (i j : Nat) :=
  if buildsLayouts i j then
    (Loop.producer i j).any fun slot => keeps keep i j &&
      keep.all (fun d => !inLayout i j d) && decide (slot.1 ∉ keep)
  else Loop.Wiring.Prelude.clear keep i j

theorem layout_kept (ad : LayoutMethods lib) (safe : ReadOnly lib)
    (step : Transition lib i j mem after)
    (ok : layoutClear keep i j = true) : Loop.Wiring.Kept keep mem after := by
  unfold layoutClear at ok
  split at ok
  · rename_i build
    cases slot : Loop.producer i j with
    | none => rw [slot] at ok; contradiction
    | some pair =>
      obtain ⟨out,fn⟩ := pair
      simp only [slot,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨p,_,_,valid,here,rfl,rfl⟩ := step
      obtain ⟨e,event,_,reply,stored,_⟩ := Loop.produced slot valid here
      obtain ⟨m,args⟩ := prepared_at valid here event
      have obs := valid.called
      rw [event] at obs
      obtain ⟨_,call⟩ := obs.visible
      have writes := ad.writes _ _ _ _ _ _ _ build reply
      have post : Loop.Wiring.Kept keep e.taken e.written :=
        Parents.local_effects call.changed writes ok.1.2
      rw [stored]
      exact ((args.saved _ ok.1.1).trans post).write _ ok.2
  exact step.kept safe ok

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
