module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDirectConfig

@[expose] public section
/-! Derive the batch collector gate argument and the live rotation parameters at every layout query. -/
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
variable {ad : StatementAdapters}
def RotationNumbers (lib : Imports S) (pick : Decode α S) (entry : Input α S) (k : Nat) :=
  ∀ v x mem xs ans y a j m,
    Reach lib pick entry (role true v) x mem xs ans y a →
    Before lib (role true v) j (enter (role true v) mem xs) m →
    inInterval (rotationSpan v) (rotationPath v).query j = true →
    RotationReady v k (enter (role true v) mem xs) m

theorem KeyOrigin.rotation_numbers (init : KeyOrigin lib entry packet k)
    (std : PreludeMethods lib radix other) (service : Adapts lib ad)
    (input : GateInput entry.api entry.gates entry.heap)
    (one : entry.api.kind = .direct16 → k = 1) : RotationNumbers lib pick entry k := by
  intro v x mem xs ans y a j m reach before pc
  have start := Parents.front_of_reach init.seed init.host.foreign init.fixed reach
  apply rotation_preserved init.host init.storage before pc
  cases v with
  | direct16 =>
    obtain ⟨api,main⟩ := start.direct rfl
    exact fun _ _ => direct_begin main std init.host init.storage (one (by rw [api];rfl))
  | batch =>
    obtain ⟨_,main,gates⟩ := start.fused rfl
    exact fun _ _ => fused_begin main gates std
  | general17 =>
    have gates := reached_lengths init.host.foreign service init.seed init.fixed input reach
    exact fun _ _ => prefix_begin (start.prefixed rfl).2 gates std

theorem RotationNumbers.collect (nums : RotationNumbers lib pick entry k)
    (loans : VectorLoans lib) (many : v ≠ .direct16)
    (visit : VisitedFrame lib pick entry fuel depth (role true v) x mem xs post ans y a ps)
    (seen : Occurs ps (collectorSite true v).collectPC p) (event : p.event = some ev) :
    ev.request.values[0]? = some (.bits k) := by
  have run := visit.2.2.2
  rw [←collector_method] at run
  apply collector_counter loans (by cases v <;> first | rfl | contradiction) seen run event
  intro m before
  have pos : inInterval (rotationSpan v) (rotationPath v).query
      (collectorSite true v).startPC = true := by cases v <;> decide
  rw [collector_method] at before
  have ready := nums _ _ _ _ _ _ _ _ _ visit.1 before pos
  rw [show counterSlot (collectorSite true v) = 11 by cases v <;> rfl]
  exact ready.gates many

theorem RotationNumbers.query (nums : RotationNumbers lib pick entry k)
    (init : RotationOrigin lib entry num)
    (visit : VisitedFrame lib pick entry fuel depth (role true v) x mem xs post ans y a ps)
    (seen : Occurs ps (rotationPath v).query p) : RotationReady v k p.mem p.mem := by
  have prior := seen.prefix_run visit.2.2.2
  exact (nums _ _ _ _ _ _ _ _ _ visit.1 prior (by simp [inInterval])).existing
    (rotation_existing init.storage init.host prior (.inr rfl))

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
