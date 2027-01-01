module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshWrapperMirror

@[expose] public section
/-! Move every decoded slice and any shared proof argument back to the calling heap. -/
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

def inFrame (i : Nat) (mem : Heap) (xs : List Datum) (n : Nat) :=
  enter i mem xs (.localSlot (n+1))

theorem frame_arg (arity : xs.length = (sourceBody i).arity) (idx : n < (sourceBody i).arity) :
    ∃ arg, xs[n]? = some arg ∧ inFrame i mem xs n = value push arg := by
  have bound : n < xs.length := arity.symm ▸ idx
  exact ⟨_,List.getElem?_eq_getElem bound, MachineCode.arg arity (List.getElem?_eq_getElem bound)⟩

def liftedSlice (xs : List Datum) := xs.map (value push)

structure CallerReads (lift : Bool) (mem : Heap) (xs : List Datum) (cells : PortCells) : Prop where
  roots : (xs[2]?.bind (borrowRoots mem)).map liftedSlice = some cells.roots
  stages : (xs[3]?.bind (borrowSlice mem)).map liftedSlice = some cells.stages
  plain : lift = false → cells.layouts = none
  layouts : lift = true → ∃ rows, xs[4]?.bind (borrowSlice mem) = some rows ∧
    cells.layouts = some (liftedSlice rows)
  proof : ∀ ptr, xs[if lift then 5 else 4]? = some (.pointer ptr none) →
    (ptr.load mem).map (value push) = some cells.proof

theorem wrapper_reads
    (sent : PreparedAt (deferredEntry lift) 0 (enter (deferredEntry lift) mem xs) middle ev)
    (arity : xs.length = (sourceBody (deferredEntry lift)).arity)
    (read : portCells ev.taken ev.request.values = some cells) :
    CallerReads lift mem xs cells := by
  have fields := port_fields read
  have h := wrapper_mirror sent
  constructor
  · obtain ⟨arg,idx,harg⟩ := frame_arg (mem := mem) (n := 2) arity (by cases lift <;> decide)
    have roots := fields.roots
    unfold inFrame at harg
    rw [(wrapper_roots sent).1,Option.bind_some,harg,borrow_roots_push h] at roots
    rw [idx,Option.bind_some]
    exact roots
  · obtain ⟨arg,idx,harg⟩ := frame_arg (mem := mem) (n := 3) arity (by cases lift <;> decide)
    have stages := fields.stages
    unfold inFrame at harg
    rw [(wrapper_stages sent).1,Option.bind_some,harg,borrow_slice_push h] at stages
    rw [idx,Option.bind_some]
    exact stages
  · rintro rfl
    have opts := fields.layouts
    rw [wrapper_option sent,Option.bind_some] at opts
    exact (Option.some.inj opts).symm
  · rintro rfl
    obtain ⟨arg,idx,harg⟩ := frame_arg (mem := mem) (n := 4) arity (by decide)
    have opts := fields.layouts
    rw [wrapper_option sent,Option.bind_some,layoutArg,ite_eq_left rfl,borrowLayouts] at opts
    unfold inFrame at harg
    rw [harg,borrow_slice_push h] at opts
    obtain ⟨vs,hit,eq⟩ := Option.map_eq_some_iff.mp opts
    obtain ⟨rows,got,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨rows,by rw [idx,Option.bind_some]; exact got,eq.symm⟩
  · intro ptr arg
    have src : enter (deferredEntry lift) mem xs (.localSlot (proofSlot lift)) =
        .pointer (migrate push ptr) none := by
      have ok := MachineCode.arg (mem := mem) arity arg
      cases lift <;> exact ok
    have pf := fields.proof
    rw [wrapper_proof sent src,Option.bind_some,borrowOne,h.load] at pf
    exact pf

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
