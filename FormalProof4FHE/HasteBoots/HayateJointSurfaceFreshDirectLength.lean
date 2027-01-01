module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRotationSend

@[expose] public section
/-! Use the required success edge of the direct rotation coefficient comparison. -/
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
open Loop (signal unequal Word)
open Loop.Wiring (taken)
open HayateRustUllbcEval (vectorLen)
def DirectRow (b : Bool) (api : Surface) (packet : Datum) (n : Nat) :=
  ∀ (m : Heap) ℓ, m (.allocation ℓ) = packet →
    ∃ rows, ((collectorSite b .direct16).digitRef (packetRef b api ℓ)).load m =
      some (.vector rows) ∧ rows.length = n

def directLengthPrior : Incoming
  | 67 => some 65
  | 70 => some 67
  | 72 => some 70
  | 75 => some 72
  | 76 => some 75
  | 78 => some 76
  | _ => none

set_option maxHeartbeats 46000000 in
theorem direct_length_path : uniqueFrom 5 directLengthPrior = true ∧
    Required 5 9 ∧ Located 5 9 78 := by decide +kernel

theorem direct_length_read (main : Main packet api mem) (data : DirectRow true api packet n)
    (std : PreludeMethods lib radix other) (step : Transition lib 5 65 mem after) :
    Loop.Word after 69 n := by
  obtain ⟨ℓ,cell,ref⟩ := main.proof
  obtain ⟨rows,loaded,rfl⟩ := data mem ℓ cell
  have args : Wired 5 65 mem
      [.pointer (ScheduleSite.direct.digitRef (Parents.rotation api ℓ)) none] [] := by
    rw [←overwrite ref]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  exact length_value (radix := radix) (other := other) (ptr := ScheduleSite.direct.digitRef (Parents.rotation api ℓ))
    (packet_outer true api ℓ) loaded args (step.foreign (fn := 86) std rfl rfl args)

theorem direct_length_signal (row : Loop.Word mem 69 n) (digits : mem (.localSlot 49) = .bits 8) :
    signal 5 67 68 mem = some (unequal n 17) := by
  rw [←row.store,←overwrite digits]
  rfl

theorem KeyOrigin.direct_length (init : KeyOrigin lib entry packet k)
    (nums : RotationNumbers lib pick entry k) (boundary : Cells.Boundary lib)
    (std : PreludeMethods lib radix other)
    (visit : VisitedFrame lib pick entry fuel depth 5 x mem xs post ans y a ps)
    (data : DirectRow true entry.api packet n) : n = 17 := by
  obtain ⟨back,required,located⟩ := direct_length_path
  obtain ⟨_,target⟩ := required_pc boundary visit required located
  obtain ⟨_,start,_⟩ := target.segment (srcPC := 70) (pcs := [70,72,75,76])
    back (by decide) rfl
  obtain ⟨_,next,edge⟩ := step_back (j := 67) start back (by decide) (by decide) rfl
  obtain ⟨_,prior,call⟩ := step_back (j := 65) next back (by decide) (by decide) rfl
  have live := init.rotation_live (v := .direct16) visit.1 prior rfl
  have ready := nums .direct16 _ _ _ _ _ _ _ _ visit.1 prior (by decide)
  have length := direct_length_read live data std call.transition
  have digits := call.transition.retained std.safe ready.digits rfl
  exact edge.compare (by decide) rfl length.2 (by decide) (direct_length_signal length digits)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
