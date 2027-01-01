module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRotationProtected

@[expose] public section
/-! Compute the rotation digit count through both Result branches in the direct caller. -/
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
open Loop.Wiring.Prelude (mainConfig rotationConfig rotPath prePath rotPrior prePrior
  rotPath_ok prePath_ok rotEntryPCs preEntryPCs rotCfgPCs preCfgPCs rotEntry_ok preEntry_ok
  rotCfg_ok preCfg_ok)
open Loop.Wiring.Prelude (okValue decomp)
open Loop.Wiring (Wired)
variable {u : Nat}
theorem directDecomposition (step : Transition lib 5 36 mem after)
    (std : PreludeMethods lib radix other) (outer : Loop.Wiring.Outer ptr)
    (arg : mem (.localSlot 38) = .pointer ptr none)
    (load : ptr.load mem = some mainConfig) :
    ∃ n u, after (.localSlot 43) = okValue 124 (decomp n u) := by
  have wire : Wired 5 36 mem [.pointer ptr none] [] := by
    rw [←overwrite arg]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  exact radix.config _ (step.receiver (fn := 78) std rfl rfl (by decide) wire
    ((wire.saved.load outer).trans load))

theorem directDigits (step : Transition lib 5 42 mem after)
    (std : PreludeMethods lib radix other) (arg : mem (.localSlot 41) = decomp n u) :
    after (.localSlot 52) = okValue 127 (.bits 8) := by
  have wire : Wired 5 42 mem [.pointer (.root (.localSlot 41)) none] [41] :=
    ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  refine radix.digits n u _ (step.receiver (fn := 80) std rfl rfl (by decide) wire ?_)
  rw [Addr.load,wire.saved.slot_eq (List.mem_singleton_self _),arg]
  rfl

theorem directControl (step : Transition lib 5 38 mem after)
    (arg : mem (.localSlot 43) = okValue 124 (decomp n u)) :
    after (.localSlot 42) = okValue 123 (decomp n u) := by
  apply step.observed
  intro x fuel depth
  rw [←overwrite arg]
  rfl

theorem directMove (step : Transition lib 5 40 mem after)
    (arg : mem (.localSlot 42) = okValue 123 (decomp n u)) :
    after (.localSlot 41) = decomp n u := by
  apply step.observed
  intro x fuel depth
  rw [←overwrite arg]
  rfl

theorem directMapped (step : Transition lib 5 45 mem after)
    (arg : mem (.localSlot 52) = okValue 127 (.bits 8)) :
    after (.localSlot 51) = okValue 126 (.bits 8) := by
  apply step.observed
  intro x fuel depth
  rw [←overwrite arg]
  rfl

theorem directBranch (step : Transition lib 5 47 mem after)
    (arg : mem (.localSlot 51) = okValue 126 (.bits 8)) :
    after (.localSlot 50) = okValue 125 (.bits 8) := by
  apply step.observed
  intro x fuel depth
  rw [←overwrite arg]
  rfl

theorem directRead (step : Transition lib 5 50 mem after)
    (arg : mem (.localSlot 50) = okValue 125 (.bits 8)) :
    after (.localSlot 49) = .bits 8 := by
  apply step.observed
  intro x fuel depth
  rw [←overwrite arg]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
