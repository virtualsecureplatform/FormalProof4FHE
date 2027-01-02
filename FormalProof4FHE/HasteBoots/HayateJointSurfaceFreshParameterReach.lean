module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshParameterCall

@[expose] public section
/-! Derive the coefficient reference and row geometry in any reached rotation verifier. -/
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
structure RotationOrigin (lib : Imports S) (entry : Input α S) (num : Option Nat) : Prop where
  profile : RoleRows entry.heap (profileRole (.root (.allocation 0)) 0) num
  host : Parents.Host lib
  storage : Storage lib
  methods : ParameterMethods lib

theorem rotation_parent (seen : Reach lib pick entry (role true v) x mem xs ans y a) :
    ∃ i x₀ m ys ans₀ y₀ a₀, (i = 0 ∨ i = 1 ∨ i = 4) ∧
      Reach lib pick entry i x₀ m ys ans₀ y₀ a₀ ∧
      Nested lib i 51 (role true v) (enter i m ys) (enter (role true v) mem xs) := by
  obtain ⟨i,j,_,_,_,_,_,_,prev,edge,_,call⟩ :=
    parent_frame seen (by cases entry.api <;> cases v <;> decide)
  have valid : (i = 0 ∨ i = 1 ∨ i = 4) ∧ j = 51 := by
    cases v
    · change (i == 0 && j == 51) = true at edge
      simp at edge
      exact ⟨.inl edge.1,edge.2⟩
    · change (i == 1 && j == 51) = true at edge
      simp at edge
      exact ⟨.inr (.inl edge.1),edge.2⟩
    change (i == 4 && j == 51) = true at edge
    simp at edge
    exact ⟨.inr (.inr edge.1),edge.2⟩
  obtain ⟨parent,rfl⟩ := valid
  exact ⟨_,_,_,_,_,_,_,parent,prev,call⟩

theorem RotationOrigin.frame (init : RotationOrigin lib entry num)
    (seen : Reach lib pick entry (role true v) x mem xs ans y a) :
    ParameterRows (enter (role true v) mem xs) num := by
  obtain ⟨i,_,_,_,_,_,_,parent,prev,call⟩ := rotation_parent seen
  exact init.methods.inner parent init.host.foreign
    (bundle_reach init.profile init.host.foreign prev (by omega)) call

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
