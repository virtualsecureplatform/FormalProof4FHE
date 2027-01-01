module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowComparison

@[expose] public section
/-! Propagate the comparison pointer through both lookup wrappers to the algebra verifier. -/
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
theorem row_origin (prior : Before lib i 0 origin mem) (empty : rowPrior i = [])
    (closed : rowRegion i 0 = true) (top : i < count) : mem = origin := by
  refine row_last (F := fun m => m = origin)
    (row_history prior (by simp [inInterval]) closed top rfl ?_)
  intro _ _ _ zone
  rw [empty] at zone
  contradiction

theorem RowArgument.straight (fixed : value push packet = packet)
    (address : RowAddress path₀) (start : RowArgument 21 packet path₀ origin)
    (call : Nested lib 21 0 23 origin after) :
    RowArgument 23 packet path₀ after := by
  obtain ⟨ℓ,tx,live,cell,ptr⟩ := start
  obtain ⟨m,prior,sent⟩ := call
  obtain rfl := row_origin prior rfl (by decide +kernel) (by decide)
  refine row_forward sent fixed cell address (d := 13) (n := 5) (tmp := 18)
    rfl rfl rfl rfl live.separate ?_ ?_
  · intro m ops
    refine ops.extract (lo := 9) (len := 1) live.transcript rfl ?_
    intro m arg
    rw [←overwrite arg]
    rfl
  intro m ops
  refine ops.extract (lo := 19) (len := 1) ptr rfl ?_
  intro m arg
  rw [←overwrite arg]
  rfl

theorem RowArgument.stacked (safe : RowStorage lib) (fixed : value push packet = packet)
    (address : RowAddress path₀) (start : RowArgument 22 packet path₀ origin)
    (call : Nested lib 22 34 24 origin after) :
    RowArgument 24 packet path₀ after := by
  obtain ⟨ℓ,tx,live,cell,ptr⟩ := start
  obtain ⟨m,prior,sent⟩ := call
  have held := safe.reached live (by decide) prior
  have current := (held.slot_eq (by decide)).trans ptr
  refine row_forward sent fixed (held.cell.trans cell) address (d := 57) (n := 5) (tmp := 66)
    rfl rfl rfl rfl live.separate (fun _ ops => safe.forwarded live (by decide) prior ops) ?_
  intro m ops
  refine ops.extract (lo := 7) (len := 1) current rfl ?_
  intro m arg
  rw [←overwrite arg]
  rfl

theorem RowArgument.algebra (safe : RowStorage lib) (fixed : value push packet = packet)
    (address : RowAddress path₀) (start : RowArgument (innerVerifier v) packet path₀ origin)
    (call : Nested lib (innerVerifier v) (rowEnd (innerVerifier v)) (algebraFor v) origin after) :
    RowArgument (algebraFor v) packet path₀ after := by
  cases v with
  | direct16 => exact start.straight fixed address call
  | _ => exact start.stacked safe fixed address call

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
