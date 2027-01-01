module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshWorkerReturn

@[expose] public section
/-! The three generated visit_gates instances and their FnMut receivers. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request prepare resolve)
open HayateRustUllbcMove (takeAll)
open HayateRustUllbc (Invocation End BasicBlock)
open HayateRustUllbcEffects (base destination follow store_away Path Change effects)
open HayateRustUllbcWriteback (Updates)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustUllbcStore (replace root_eq)
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 44000

namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps moved_slot Before mutableAt)
open Loop.Wiring (Kept)
open Loop.Wiring.Prelude (Transition Walk)
open Loop.Wiring.Scratch (locals_kept args_kept allowed writable operation write_kept)
open Loop (overwrite)
variable {S : Type} {i j k l d n fuel depth idx : Nat} {lib : Imports S}
    {x y : S} {mem post after mid src dst current taken : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {ev : Receipt} {bb : BasicBlock} {req : Request}
    {keep : List Nat} {code : End} {loans : List Path} {cs : List Change} {inv : Invocation}
    {loc : Root} {ptr : Addr} {r : Datum}
variable {pc : Option Nat} {event : Option Receipt} {written : Heap} {hold : List Nat}
open Parents (apart readPart)
open Loop (Incoming uniqueFrom)
variable {wkr : Nat} {val : Datum} {off len transcript : Nat}
    {tail : List Datum} {pcs : List Nat} {origin : Heap}
variable {srcPC target : Nat}
inductive Visitor
  | rotation
  | known
  | extract

variable {g : Visitor}

def Visitor.method : Visitor → Nat
  | .rotation => 44
  | .known => 64
  | .extract => 65

def Visitor.callback : Visitor → Nat
  | .rotation => 50
  | .known => 78
  | .extract => 79

def Visitor.cell (g : Visitor) := 2 * closureSlot g.callback

def Visitor.tag (g : Visitor) := closureTag g.callback

theorem Visitor.active (g : Visitor) : worker g.callback := by
  cases g <;> simp [callback,worker]

theorem Visitor.dispatch (g : Visitor) : nestedAt [1,4,7] g.method 4 g.callback = true := by
  cases g <;> decide +kernel

theorem Visitor.receiver (ops : FixedArgs g.method 4 mem mid xs)
    (ref : mem (.localSlot 4) = allocated g.cell) :
    xs[0]? = some (allocated g.cell) := by
  rw [ops.moved 0 16 (by cases g <;> rfl)]
  congr 1
  apply ops.ops.extract (lo := 9) (len := 1) ref (by cases g <;> decide +kernel)
  intro m eq
  rw [←overwrite eq]
  cases g <;> rfl

theorem Visitor.carries (g : Visitor) (safe : Storage lib)
    (tr : Transition lib g.method 4 mem after)
    (ref : mem (.localSlot 4) = allocated g.cell)
    (cap : mem (.allocation g.cell) = captured g.tag transcript tail)
    (diff : g.cell ≠ transcript) :
    Saved [1,4,7] g.cell mem after := by
  obtain ⟨_,_,_,_,_,_,step⟩ := nested_step tr g.dispatch
  exact safe.worker_writeback g.active step (Visitor.receiver step.args ref) cap diff



end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
