module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCollectorOrigin

@[expose] public section
/-! Recover both the original proof and all full-vector inputs at any visited commitment collector. -/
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
def LoanedPacket (b : Bool) (api : Surface) (packet : Datum) (ev : Receipt) :=
  ∃ ℓ, ev.taken (.allocation ℓ) = packet ∧
    CollectorInputs (collectorSite b api.kind) (packetRef b api ℓ) ev.taken ev.request.values

theorem KeyOrigin.inputs (init : KeyOrigin lib entry packet k)
    (std : PreludeMethods lib radix other) (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (loans : VectorLoans lib) (one : entry.api.kind = .direct16 → k = 1)
    (visit : VisitedFrame lib pick entry fuel depth (role b entry.api.kind) x mem xs post ans y a ps)
    (seen : Occurs ps (collectorSite b entry.api.kind).collectPC p) (event : p.event = some ev) :
    LoanedPacket b entry.api packet ev ∧
      ∃ m, Before lib (role b entry.api.kind) (collectorSite b entry.api.kind).startPC
        (enter (role b entry.api.kind) mem xs) m ∧
        Loop.Wiring.Kept (collectorSite b entry.api.kind).protectedSlots m ev.taken := by
  rw [←collector_method] at visit
  obtain ⟨m,prior,take⟩ := loans.request seen visit.2.2.2 event
  obtain ⟨ℓ,stored,ref⟩ := init.collected std read one visit.1 prior
  obtain ⟨data,saved⟩ := take _ ref (packet_outer b entry.api ℓ)
  refine ⟨⟨ℓ,(saved.allocations _).trans stored,data⟩,m,?_,saved⟩
  rw [collector_method] at prior
  exact prior

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
