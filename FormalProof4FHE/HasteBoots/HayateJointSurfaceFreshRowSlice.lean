module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowInner

@[expose] public section
/-! Use the actual vector length returned by the Rust dereference of the comparison proof. -/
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
def RowsInPacket (api : Surface) (b : Bool) (packet : Datum) (matrix : Vec (Vec Index)) :=
  ∀ ℓ mem, mem (.allocation ℓ) = packet →
    (countsAddr api b ℓ).load mem = some (.vector (storedCounts matrix))

def RowSliceAt (api : Surface) (b : Bool) (packet : Datum) (matrix : Vec (Vec Index))
    (d : Nat) (mem : Heap) :=
  ∃ ℓ, mem (.allocation ℓ) = packet ∧ mem (.localSlot d) =
    .pointer (countsAddr api b ℓ) (some (storedCounts matrix).length)

set_option maxRecDepth 85000 in
set_option maxHeartbeats 11000000 in
theorem row_deref (safe : RowStorage lib)
    (data : RowsInPacket api b packet matrix)
    (here : RowArgument (algebraFor v) packet (comparisonAddr api b) mem)
    (step : Transition lib (algebraFor v) 86 mem after) :
    RowSliceAt api b packet matrix 125 after := by
  obtain ⟨ℓ,tx,_,cell,ptr⟩ := here
  obtain ⟨mid,ev,read⟩ := pure_step (d := 125) (fn := 1349) step
    (safe.slice v) (by cases v <;> decide +kernel)
  have head : mid (.localSlot 126) = .pointer (countsAddr api b ℓ) none := by
    refine read.ops.extract (lo := 13) (len := 2) ptr (by cases v <;> rfl) ?_
    intro m live
    rw [←overwrite live]
    cases v <;> rfl
  have sent := (read.moved 0 126 (by cases v <;> rfl)).trans (congrArg some head)
  have input := ((read.saved [] (by cases v <;> rfl)).allocations ℓ).trans cell
  obtain ⟨rows,load,ans⟩ := vector_argument read.answer sent
  rw [data _ _ input] at load
  cases load
  refine ⟨ℓ,?_,read.stored.trans ans⟩
  rw [read.post]
  exact input

theorem row_slice (safe : RowStorage lib)
    (data : RowsInPacket api b packet matrix)
    (start : RowArgument (algebraFor v) packet (comparisonAddr api b) origin)
    (prior : Before lib (algebraFor v) 88 origin mem) :
    RowSliceAt api b packet matrix 125 mem := by
  obtain ⟨m,before,path⟩ := prior.segment (pcs := [86]) (srcPC := 86)
    (back := fun j => if j = 88 then some 86 else none)
    (by cases v <;> decide +kernel) (by cases v <;> decide) rfl
  obtain ⟨_,step,rest⟩ := path.uncons
  cases rest
  have loc : rowEnd (algebraFor v) = 86 := by cases v <;> rfl
  rw [←loc] at before
  exact row_deref safe data (start.before safe (by cases v <;> decide) before) step

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
