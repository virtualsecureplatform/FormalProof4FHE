module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshStorageRouter

@[expose] public section
/-! Record the provenance of each reference sent through the two switching handoff functions. -/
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
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
open HayateRustUllbcHeap (operand)
open Loop.Wiring.Prelude (keyConfig switchingConfig)
variable {src dst ty off : Nat} {place : Place}
variable {solo : Bool}
open HayateRustUllbcHeap (Root)
open HayateRustUllbcEffects (Change)
open HayateRustUllbcEffects (base destination follow store_away Path)
open HayateRustUllbcWriteback (Updates)
variable {key : Bool} {cs : List Change} {c : Change} {loans : List Path}
    {loc : Root} {more : List Nat}
open HayateRustUllbc (Invocation End BasicBlock)
open HayateRustUllbcExit (leave drop)
open Loop.Wiring.Scratch (direct allowed writable operation write_kept take_kept unchanged)
open Parents (AtExit Issued Prepared mutableAt)
variable {inv : Invocation} {exit : End} {bb : BasicBlock} {event : Option Receipt}
variable {pc : Option Nat}
open Loop.Wiring.Prelude (Walk)
open Loop (indexAt countWith)
open Parents (segment localPointer)
variable {pcs : List Nat} {back : Incoming} {origin : Heap}
open Parents (readPart)
variable {id tag slot : Nat}
variable {P : Heap → Prop} {exceptions : List Nat}
open Loop.Wiring.Prelude (Other Radix primitive keyPrior keyEntryPCs GateSlice okValue)
variable {radix : Radix} {other : Other}
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring.Prelude (keyPath_ok keyEntry_ok)
variable {m₀ : Heap}
open Parents (Nested Main Configuration switchAddress rotation switching switching_push
  ambient outer_push Counted Foreign Slicing)
variable {api : Surface} {packet : Datum} {ℓ : Nat} {a₀ a₁ : Addr}
def relayId (solo : Bool) := if solo then 17 else 18

structure KeyRelay (solo : Bool) (api : Surface) (packet : Datum) (k : Nat) (mem : Heap) : Prop where
  transcript : ∃ id, mem (.localSlot 1) = .pointer (.root (.allocation (2*id))) none
  setup : ∃ a, Loop.Wiring.Outer a ∧ mem (.localSlot 3) = .pointer (migrate push a) none ∧
    (switchingConfig (migrate push a)).load mem = some keyConfig
  proof : ∃ ℓ, mem (.allocation (2*ℓ+1)) = packet ∧
    mem (.localSlot 7) = .pointer (Parents.switching api (2*ℓ+1)) none
  gates : solo = false → GateSlice k mem 4

def KeyPacket (api : Surface) (packet : Datum) (mem : Heap) :=
  ∃ ℓ, shield true [] (.allocation ℓ) = true ∧ mem (.allocation ℓ) = packet ∧
    mem (.localSlot 7) = .pointer (Parents.switching api ℓ) none

theorem KeyPacket.saved (live : KeyPacket api packet mem)
    (saved : Shielded true [1,7] mem after) : KeyPacket api packet after := by
  obtain ⟨ℓ,secure,cell,ref⟩ := live
  have same := saved.thin (more := []) (by simp)
  exact ⟨ℓ,secure,(same _ secure).trans cell,(saved.slot (by decide)).trans ref⟩

theorem secure_twice (outer : Loop.Wiring.Outer ptr) :
    SecureRef true (migrate push (migrate push ptr)) := by
  induction ptr with
  | root r =>
    cases r with
    | localSlot d => exact False.elim (outer d rfl)
    | global d => intro r eq; cases eq; rfl
    | allocation d => intro r eq; cases eq; exact secure_input d
  | staticText => intro r eq; cases eq
  | field _ _ _ ih | element _ _ ih | metadata _ ih | slice _ _ ih => exact ih outer

theorem relay_payload
    (copy : ambient i mem after) (cfg : Configuration mem a₀)
    (cell : mem (.allocation ℓ) = packet) (fixed : value push packet = packet)
    (setup : after (.localSlot 3) = .pointer (migrate push (switchAddress a₀)) none)
    (proof : after (.localSlot 7) = .pointer (migrate push (Parents.switching api ℓ)) none)
    (transcript : after (.localSlot 1) = .pointer (.root (.allocation (2*id))) none)
    (gates : solo = false → GateSlice k after 4) : KeyRelay solo api packet k after :=
  ⟨⟨id,transcript⟩,⟨switchAddress a₀,cfg.outside,setup,(cfg.enter copy).switching⟩,
    ⟨ℓ,(copy.cell cell).trans fixed,by rw [←switching_push];exact proof⟩,gates⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
