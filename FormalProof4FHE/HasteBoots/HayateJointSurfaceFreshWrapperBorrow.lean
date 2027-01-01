module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshWrapperCall

@[expose] public section
/-! Invert a successful Rust slice reborrow and identify its original pointer and length. -/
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

theorem slice_source (ok : localSteps [reborrow src dst sTy rTy mTy tTy] mem = some after) :
    ∃ ptr n, mem (.localSlot src) = .pointer ptr (some n) := by
  obtain ⟨m,step₁,_⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨v,t⟩,read,_⟩ := Option.bind_eq_some_iff.mp step₁
  change borrow mem (.deref (.slot src sTy) rTy) (.copy (.metadata (.slot src sTy) mTy)) =
    some (v,t) at read
  obtain ⟨addr,_,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨x,m'⟩,hit,_⟩ := Option.bind_eq_some_iff.mp rest
  have taken := HayateRustUllbcMove.original hit
  simp only [operand,HayateRustUllbcHeap.read,address,Option.bind_eq_bind,Option.bind_some,
    pure,Addr.load] at taken
  cases eq : mem (.localSlot src) with
  | pointer a opt =>
    cases opt with
    | some n => exact ⟨_,_,rfl⟩
    | none => rw [eq] at taken; contradiction
  | _ => rw [eq] at taken; contradiction

theorem slice_input {last : Nat} (ops : Locals i j mem middle)
    (safe : apart i j lo len src last = true)
    (instruction : (source i j).map (fun b => (b.body.drop lo).take 1) =
      some [reborrow src dst sTy rTy mTy tTy]) :
    ∃ ptr n, mem (.localSlot src) = .pointer ptr (some n) := by
  obtain ⟨raw,hit,steps⟩ := ops
  rw [hit,Option.map_some,Option.some.injEq] at instruction
  simp only [apart,hit,Option.any_some,Bool.and_eq_true] at safe
  obtain ⟨m,left,rest⟩ := splitSteps (n := lo) steps
  obtain ⟨u,one,_⟩ := splitSteps (n := 1) rest
  rw [instruction] at one
  rw [←(locals_kept left safe.1).slot_eq (List.mem_singleton_self _)]
  exact slice_source one

theorem live_slice (ops : Locals i j mem middle)
    (safe : apart i j lo 1 src dst = true)
    (instruction : (source i j).map (fun b => (b.body.drop lo).take 1) =
      some [reborrow src dst sTy rTy mTy tTy]) :
    ∃ ptr n, mem (.localSlot src) = .pointer ptr (some n) ∧
      middle (.localSlot dst) = .pointer ptr (some n) := by
  obtain ⟨a,k,arg⟩ := slice_input ops safe instruction
  exact ⟨_,_,arg,ops.slice arg safe instruction⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
