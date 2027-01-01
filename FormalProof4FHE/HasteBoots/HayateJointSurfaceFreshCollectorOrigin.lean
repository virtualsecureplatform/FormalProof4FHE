module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshKeyLifetime

@[expose] public section
/-! Recover the submitted rotation or switching packet at the first vector borrow. -/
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
def collectorSite : Bool → Entry → ScheduleSite
  | true,.direct16 => .direct
  | true,.batch => .fused
  | true,.general17 => .prefixed
  | false,.direct16 => .singleKey
  | false,_ => .batchKey

theorem collector_method (b : Bool) (v : Entry) :
    (collectorSite b v).path.method = role b v := by cases b <;> cases v <;> rfl

def packetRef (b : Bool) (api : Surface) (ℓ : Nat) :=
  if b then Parents.rotation api ℓ else Parents.switching api ℓ

theorem packet_outer (b : Bool) (api : Surface) (ℓ : Nat) :
    Loop.Wiring.Outer (packetRef b api ℓ) := by
  cases b <;> cases api <;> intro _ <;> exact nofun

theorem KeyOrigin.rotation_live (init : KeyOrigin lib entry packet k)
    (reach : Reach lib pick entry (role true v) x mem xs ans y a)
    (prior : Before lib (role true v) j (enter (role true v) mem xs) after)
    (point : rotationRegion v j = true) : Main packet entry.api after := by
  have start := Parents.front_of_reach init.seed init.host.foreign init.fixed reach
  have main : Main packet entry.api (enter (role true v) mem xs) := by
    cases v with
    | direct16 => exact (start.direct rfl).2
    | batch => exact (start.fused rfl).2.1
    | general17 => exact (start.prefixed rfl).2
  exact main.kept init.live (rotation_saved init.storage init.host prior point)

theorem KeyOrigin.collected (init : KeyOrigin lib entry packet k)
    (std : PreludeMethods lib radix other) (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (one : v = .direct16 → k = 1)
    (reach : Reach lib pick entry (collectorSite b v).path.method x mem xs ans y a)
    (prior : Before lib (collectorSite b v).path.method (collectorSite b v).startPC
      (enter (collectorSite b v).path.method mem xs) after) :
    ∃ ℓ, after (.allocation ℓ) = packet ∧
      after (.localSlot (collectorSite b v).payloadSlot) = .pointer (packetRef b entry.api ℓ) none := by
  cases b with
  | true =>
    rw [collector_method] at reach prior
    have data := init.rotation_live reach prior (by cases v <;> rfl)
    obtain ⟨ℓ,cell,ref⟩ := data.proof
    refine ⟨ℓ,cell,?_⟩
    rw [show (collectorSite true v).payloadSlot = 4 by cases v <;> rfl]
    exact ref
  | false =>
    have site : collectorSite false v = keySite (HayateRustRoles.singleGate v) := by cases v <;> rfl
    rw [site] at reach prior ⊢
    obtain ⟨ℓ,_,cell,ref⟩ := init.packet_live std read reach
      (fun h => one (by cases v <;> first | rfl | contradiction)) prior (by cases v <;> rfl)
    refine ⟨ℓ,cell,?_⟩
    rw [show (keySite (HayateRustRoles.singleGate v)).payloadSlot = 7 by cases v <;> rfl]
    exact ref

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
