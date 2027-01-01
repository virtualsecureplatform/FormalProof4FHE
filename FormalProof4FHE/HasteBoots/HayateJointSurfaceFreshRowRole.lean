module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowCatalog

@[expose] public section
/-! Take the decomposition field from the submitted role payload at its actual call site. -/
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
def roleSend : Bool → Entry → Nat
  | true, .direct16 => 214
  | true, .batch => 333
  | true, .general17 => 353
  | false, .direct16 => 228
  | false, _ => 420

def roleOffset : Bool → Entry → Nat
  | true, .direct16 => 7
  | true, _ => 28
  | false, .direct16 => 4
  | false, _ => 24

def roleTransmit : Bool → Entry → Nat
  | true, .direct16 => 199
  | true, .batch => 326
  | true, .general17 => 346
  | false, .direct16 => 219
  | false, _ => 415

theorem role_decomposition
    (ops : Locals (role b api.kind) (lookupBlock b api.kind) mem middle)
    (ptr : mem (.localSlot (if b then 4 else 7)) = .pointer (roleAddr api b ℓ) none) :
    middle (.localSlot (roleSend b api.kind)) = .pointer (decompositionAddr api b ℓ) none := by
  refine ops.extract (lo := roleOffset b api.kind) (len := 2) ptr ?_ ?_
  · cases b <;> cases api <;> rfl
  intro m held
  rw [←overwrite held]
  cases b <;> cases api <;> rfl

theorem role_forward (fixed : value push packet = packet)
    (sent : Sends (role b api.kind) (lookupBlock b api.kind) (lookupWrapper b api.kind) mem after)
    (cell : mem (.allocation ℓ) = packet)
    (ptr : mem (.localSlot (if b then 4 else 7)) = .pointer (roleAddr api b ℓ) none)
    (separate : tx ≠ 2*ℓ+1)
    (transcript : ∀ m, Locals (role b api.kind) (lookupBlock b api.kind) mem m →
      value push (m (.localSlot (roleTransmit b api.kind))) = txCell tx) :
    RowArgument (lookupWrapper b api.kind) packet (decompositionAddr api b) after := by
  refine row_send sent fixed cell (decomposition_address api b) (d := roleTransmit b api.kind)
    (n := rowSlot (lookupWrapper b api.kind) - 1) (tmp := roleSend b api.kind)
    ?_ ?_ ?_ ?_ separate transcript (fun _ ops => role_decomposition ops ptr)
  all_goals cases b <;> cases api <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
