module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowAddresses

@[expose] public section
/-! Transfer the proof and a distinct mutable transcript argument to a relocated Rust heap. -/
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
theorem row_send (sent : Sends i j k mem after)
    (fixed : value push packet = packet)
    (cell : mem (.allocation ℓ) = packet)
    (address : RowAddress path₀)
    (stable : keeps [] i j = true)
    (first : carries i j 0 d = true)
    (second : carries i j n tmp = true)
    (pos : rowSlot k = n+1)
    (separate : tx ≠ 2*ℓ+1)
    (transcript : ∀ m, Locals i j mem m → value push (m (.localSlot d)) = txCell tx)
    (payload : ∀ m, Locals i j mem m → m (.localSlot tmp) = .pointer (path₀ ℓ) none) :
    RowArgument k packet path₀ after := by
  obtain ⟨middle,taken,xs,ops,kept,nested,args⟩ := sent.unpack stable
  have arg : after (.localSlot (rowSlot k)) = .pointer (path₀ (2*ℓ+1)) none := by
    rw [pos,args n tmp second,payload middle ops,value,address.move]
  have located : atRow (rowSlot k) (2*ℓ+1) after := by
    rw [atRow,arg,Datum.target,Option.bind_some,address.root]
  have other := (args 0 d first).trans (transcript middle ops)
  have same : Parents.ambient k mem after := ⟨_,_,kept,nested⟩
  exact ⟨2*ℓ+1,tx,⟨located,other,separate⟩,(same.cell cell).trans fixed,arg⟩

theorem row_forward (sent : Sends i j k mem after)
    (fixed : value push packet = packet)
    (cell : mem (.allocation ℓ) = packet)
    (address : RowAddress path₀)
    (stable : keeps [] i j = true)
    (first : carries i j 0 d = true)
    (second : carries i j n tmp = true)
    (pos : rowSlot k = n+1)
    (separate : tx ≠ ℓ)
    (transcript : ∀ m, Locals i j mem m → m (.localSlot d) = txCell tx)
    (payload : ∀ m, Locals i j mem m → m (.localSlot tmp) = .pointer (path₀ ℓ) none) :
    RowArgument k packet path₀ after :=
  row_send sent fixed cell address stable first second pos (tx := 2*tx+1) (by omega)
    (fun m ops => by rw [transcript m ops];rfl) payload

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
