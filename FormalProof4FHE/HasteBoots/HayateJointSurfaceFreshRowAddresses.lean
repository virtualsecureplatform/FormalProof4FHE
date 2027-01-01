module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowInstalled

@[expose] public section
/-! Locate the lookup vector inside each role of a direct, batched or wired submission. -/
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

open HayateRustUllbcHeap (Root)
open HayateRustUllbcEffects (Change base destination follow store_away Path)
open HayateRustUllbcWriteback (Updates)
open HayateRustUllbc (Invocation End BasicBlock Place)
open HayateRustUllbcExit (leave drop)
open Loop.Wiring.Scratch (direct allowed writable operation write_kept take_kept unchanged)
open Parents (AtExit Issued Prepared mutableAt Nested)
open Loop.Wiring.Prelude (Walk)
open HayateRustVerifiers (role)
variable {cs : List Change} {c : Change} {loans : List Path} {loc : Root}
    {inv : Invocation} {exit : End} {bb : BasicBlock} {event : Option Receipt}
    {pc : Option Nat} {ℓ src dst off len idx tag slot fn tmp : Nat} {origin : Heap}
    {pcs more : List Nat} {back : Incoming} {api : Surface} {b : Bool} {v : Entry}
open Parents (readPart)
variable {tx m : Nat} {F : Heap → Prop} {raw₀ : Datum}
open Parents (localPointer atCell Existing)
open WhirProofBytes (Vec Index)
variable {packet : Datum} {path₀ path₁ : Nat → Addr} {matrix : Vec (Vec Index)}
open Loop.Wiring.Prelude (Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
variable {radix : Radix} {other : Other} {solo : Bool} {ℓ₀ : Nat}
def roleAddr (api : Surface) (b : Bool) :=
  if b then Parents.rotation api else Parents.switching api

def roleType (api : Surface) (b : Bool) :=
  if b then Parents.tagFor api else if api == .direct16 then 82 else 189

def decompositionAddr (api : Surface) (b : Bool) (ℓ : Nat) :=
  (roleAddr api b ℓ).field (.adt (roleType api b) none) (if b then 5 else 3)

def decompositionType (api : Surface) := if api == .direct16 then 79 else 186

def comparisonAddr (api : Surface) (b : Bool) (ℓ : Nat) :=
  (decompositionAddr api b ℓ).field (.adt (decompositionType api) none) 1

def countsAddr (api : Surface) (b : Bool) (ℓ : Nat) :=
  (comparisonAddr api b ℓ).field (.adt 245 none) 0

def innerVerifier : Entry → Nat
  | .direct16 => 21
  | _ => 22

structure RowAddress (path₀ : Nat → Addr) : Prop where
  root : ∀ ℓ, base (path₀ ℓ) = some (.allocation ℓ)
  move : ∀ ℓ, migrate push (path₀ ℓ) = path₀ (2*ℓ+1)

theorem decomposition_address (api : Surface) (b : Bool) :
    RowAddress (decompositionAddr api b) := by
  cases api <;> cases b <;> exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem comparison_address (api : Surface) (b : Bool) :
    RowAddress (comparisonAddr api b) := by
  cases api <;> cases b <;> exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem counts_address (api : Surface) (b : Bool) :
    RowAddress (countsAddr api b) := by
  cases api <;> cases b <;> exact ⟨fun _ => rfl,fun _ => rfl⟩

def RowArgument (i : Nat) (packet : Datum) (path₀ : Nat → Addr) (mem : Heap) :=
  ∃ ℓ tx, RowLive i ℓ tx mem ∧ mem (.allocation ℓ) = packet ∧
    mem (.localSlot (rowSlot i)) = .pointer (path₀ ℓ) none

theorem RowArgument.before (safe : RowStorage lib) (start : RowArgument i packet path₀ origin)
    (active : i ∈ rowFrames) (prior : Before lib i (rowEnd i) origin mem) :
    RowArgument i packet path₀ mem := by
  obtain ⟨ℓ,tx,live,cell,ptr⟩ := start
  have held := safe.reached live active prior
  exact ⟨ℓ,tx,live.kept held,held.cell.trans cell,
    (held.slot_eq (by simp [rowLocals])).trans ptr⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
