module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitArgCatalog

@[expose] public section
/-! Recover an actual parent frame and its argument transfer from any reached loop entry. -/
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

open HayateRustMir (events)
open HayateRustSimulation (events_append)
open HayateRustUllbcHeap (Root)
open Loop (outgoing outgoing_step)
open Erasure (State)
variable {T : Type} {l limit remaining : Nat} {D : Type} {mark : D} {pc : Option Nat}
    {ps₀ : List (Passage S)} {rule : Nat → Heap → Nat → Prop}
    {origin : Heap} {machine : Imports (State α T)} {point : Decode α (State α T)}
    {input : Input α (State α T)}
variable {start stop : State α T} {path : List (Passage (State α T))}
    {dst src : Nat}
variable {g : DigestLoop} {part part' : LoopPart}
variable {v₀ : LoopBound} {s₀ : Nat}
open Parents (mutableAt)
open Loop.Wiring.Scratch (plainStep resultMem)
open Loop.Wiring (Wired)
open Loop (quiet_frame producer)
open HayateRustUllbcEffects (Change effects)
open HayateRustUllbcStore (away replace root_eq)
variable {r : Nat} {cs : List Change} {w : Datum}

open Loop.Wiring.Prelude (Walk)
open Parents (readPart)
variable {ℓ tx size : Nat}
open HayateRustUllbcEffects (base)
variable {f : PureFn}
open Parents (Nested)
open HayateRustUllbc (BasicBlock Invocation)
open HayateRustVerifiers (role)
variable {inv : Invocation} {bb : BasicBlock} {it : DigestIter}
    {b : Bool} {v : Entry} {api : Surface} {a₀ a₁ : Addr}

def AtEntry (lib : Imports S) (pick : Decode α S) (entry : Input α S) (i : Nat) (m : Heap) :=
  ∃ x mem xs ans y a, Reach lib pick entry i x mem xs ans y a ∧ m = enter i mem xs

theorem AtEntry.caller (entered : AtEntry lib pick entry k after) (frame : k ∈ countFrames) :
    ∃ i j m, AtEntry lib pick entry i m ∧ countCaller i j k = true ∧ Nested lib i j k m after := by
  obtain ⟨_,_,_,_,_,_,live,rfl⟩ := entered
  cases live with
  | first =>
    have bad : entry.api.id ∉ countFrames := by cases entry.api <;> decide
    contradiction
  | @child fuel depth i k x y mem post xs ans a ps p ref ev parent frame pass path member
      called link event =>
    have occurrence : Occurs ps p.number p := ⟨member,rfl⟩
    have valid := occurrence.valid path
    obtain ⟨ev',hit,recorded,_⟩ := valid.real frame.top link called
    cases Option.some.inj (hit.symm.trans event)
    have got := valid.called
    rw [hit] at got
    obtain ⟨⟨dest,unwind,term⟩,call⟩ := got.visible
    have coded := coherent frame.top valid.hit term
    obtain ⟨result,_,_,arity⟩ := private_call coded call.prepared (reports coded recorded) link
    have target := (resolved i p.number call.prepared).symm.trans result
    exact ⟨_,_,_,⟨_,_,_,_,_,_,parent,rfl⟩,count_caller frame.top valid.hit term target,
      _,occurrence.prefix_run path,_,_,_,_,_,_,_,valid.hit,term,valid.localRun,call.prepared,
        arity,rfl⟩

theorem AtEntry.one (entered : AtEntry lib pick entry k after) (frame : k ∈ countFrames)
    (unique : ∀ u v, countCaller u v k = true → u = i ∧ v = j) :
    ∃ m, AtEntry lib pick entry i m ∧ Nested lib i j k m after := by
  obtain ⟨_,_,m,seen,allowed,step⟩ := entered.caller frame
  obtain ⟨rfl,rfl⟩ := unique _ _ allowed
  exact ⟨m,seen,step⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
