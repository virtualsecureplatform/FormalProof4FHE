module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshScheduleFlags

@[expose] public section
/-! Evaluate the projected lift query on the geometry field of the borrowed parameters. -/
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
def rowsReply : Option Nat → Datum
  | none => .data 169 (some 0) []
  | some n => .data 169 (some 1) [.bits n]

def geometryRows : Datum → Option Datum
  | .data 16 none [_,_,_,_,_,_,_,.data 61 (some 0) [_],_] => some (rowsReply none)
  | .data 16 none [_,_,_,_,_,_,_,.data 61 (some 1)
      [.data 238 none [_,_,.bits n,_,_]],_] => some (rowsReply (some n))
  | _ => none

def liftQuery : PureFn := fun mem args =>
  match args with
  | [.pointer p none] => ((p.field (.adt 1 none) 0).load mem).bind geometryRows
  | _ => none

theorem lift_geometry {geo handle digest tag : Datum}
    (root : ptr.load mem = some (.data 1 none [geo,handle,digest,tag])) :
    liftQuery mem [.pointer ptr none] = geometryRows geo := by
  cases geo <;> simp only [liftQuery,Addr.load,root,Datum.fields,Option.bind_eq_bind,
    Option.bind_some,Datum.present] <;> rfl

theorem lift_observed (read : liftQuery mem xs = some raw) :
    ∃ p geo, xs = [.pointer p none] ∧
      (p.field (.adt 1 none) 0).load mem = some geo ∧ geometryRows geo = some raw ∧
      ∃ n, raw = rowsReply n := by
  unfold liftQuery at read
  split at read <;> try contradiction
  obtain ⟨geo,loaded,returned⟩ := Option.bind_eq_some_iff.mp read
  refine ⟨_,_,rfl,loaded,returned,?_⟩
  unfold geometryRows at returned
  split at returned <;> cases returned <;> exact ⟨_,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
