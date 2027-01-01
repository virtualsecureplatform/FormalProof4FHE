module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshWrapperOption

@[expose] public section
/-! Follow the final proof borrow and identify the four dereferenced call arguments independently. -/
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
open Parents (apart reborrow)
open HayateRustUllbcRvalue (borrow)
open HayateRustUllbcMove (take)
open HayateRustUllbcHeap (address operand)
open Loop.Wiring.Scratch (splitSteps)
variable {lo len src dst sTy rTy mTy tTy : Nat}

def proofSlot (lift : Bool) := if lift then 6 else 5

theorem wrapper_proof (sent : PreparedAt (deferredEntry lift) 0 mem middle ev)
    (input : mem (.localSlot (proofSlot lift)) = .pointer ptr none) :
    ev.request.values[5]? = some (.pointer ptr none) := by
  cases lift
  · rw [sent.moved 5 11 rfl]
    apply congrArg some
    apply sent.ops.extract (lo := 12) (len := 1) input rfl
    intro m h
    rw [← Loop.overwrite h]
    rfl
  rw [sent.moved 5 13 rfl]
  apply congrArg some
  apply sent.ops.extract (lo := 15) (len := 1) input rfl
  intro m h
  rw [← Loop.overwrite h]
  rfl

def borrowRoots (mem : Heap) (slice : Datum) : Option (List Datum) := do
  let refs ← borrowSlice mem slice
  refs.mapM (borrowOne mem)

structure ReadsAt (mem : Heap) (xs : List Datum) (cells : PortCells) : Prop where
  roots : xs[2]?.bind (borrowRoots mem) = some cells.roots
  stages : xs[3]?.bind (borrowSlice mem) = some cells.stages
  layouts : xs[4]?.bind (borrowLayouts mem) = some cells.layouts
  proof : xs[5]?.bind (borrowOne mem) = some cells.proof

theorem port_fields (got : portCells mem xs = some cells) : ReadsAt mem xs cells := by
  unfold portCells at got
  split at got <;> try contradiction
  obtain ⟨refs,ps,rest⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨rs,roots,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨ss,stages,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨ls,layouts,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨pf,proof,last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  refine ⟨?_,stages,layouts,proof⟩
  simpa only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.bind_some,borrowRoots,
    ps,Option.bind_eq_bind] using roots

theorem wrapper_tag (sent : PreparedAt (deferredEntry lift) 0 mem middle ev)
    (got : portCells ev.taken ev.request.values = some cells) :
    cells.layouts.isSome = lift := by
  have opts := (port_fields got).layouts
  rw [wrapper_option sent,Option.bind_some] at opts
  cases lift
  · change some none = some cells.layouts at opts
    rw [← Option.some.inj opts]
    rfl
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp opts
  rw [← eq]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
