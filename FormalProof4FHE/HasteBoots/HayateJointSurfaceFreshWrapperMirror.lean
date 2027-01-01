module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshWrapperProof

@[expose] public section
/-! Prove that nested slice and commitment reads commute with the Rust call frame relocation. -/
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

theorem wrapper_mirror (sent : PreparedAt (deferredEntry lift) 0
    (enter (deferredEntry lift) mem xs) middle ev) : Mirror mem ev.taken := by
  have held := wrapper_preserved sent
  intro r
  refine Eq.trans ?_ (MachineCode.mirror (deferredEntry lift) mem xs r)
  cases r with
  | localSlot d => exact held.allocations (2*d)
  | allocation d => exact held.allocations (2*d+1)
  | global g => exact held.globals g

theorem borrow_one_push (h : Mirror mem after) (v : Datum) :
    borrowOne after (value push v) = (borrowOne mem v).map (value push) := by
  cases v with
  | pointer ptr n =>
    cases n
    · exact h.load ptr
    rfl
  | _ => rfl

theorem borrow_slice_push (h : Mirror mem after) (v : Datum) :
    borrowSlice after (value push v) =
      (borrowSlice mem v).map (List.map (value push)) := by
  cases v with
  | pointer ptr n =>
    cases n with
    | none => rfl
    | some n =>
      have load := h.load (ptr.slice n)
      rw [migrate] at load
      rw [value,borrowSlice,borrowSlice,load]
      cases (ptr.slice n).load mem with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        simp only [Option.map_some,value,map_eq,Option.bind_eq_bind,Option.bind_some]
  | _ => rfl

theorem borrow_list_push (h : Mirror mem after) (vs : List Datum) :
    (vs.map (value push)).mapM (borrowOne after) =
      (vs.mapM (borrowOne mem)).map (List.map (value push)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons,List.mapM_cons,List.mapM_cons,borrow_one_push h,ih]
    cases borrowOne mem v <;> cases vs.mapM (borrowOne mem) <;> rfl

theorem borrow_roots_push (h : Mirror mem after) (v : Datum) :
    borrowRoots after (value push v) =
      (borrowRoots mem v).map (List.map (value push)) := by
  rw [borrowRoots,borrowRoots,borrow_slice_push h]
  cases borrowSlice mem v with
  | none => rfl
  | some vs => exact borrow_list_push h vs

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
