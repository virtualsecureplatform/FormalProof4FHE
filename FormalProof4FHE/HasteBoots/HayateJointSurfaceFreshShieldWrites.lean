module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshShield

@[expose] public section
/-! Relate actual stores and nested mutable argument paths to the protected memory cells. -/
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
variable {idx : Nat} {w : Heap}
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
open HayateRustUllbcHeap (operand)
open Loop.Wiring.Prelude (keyConfig switchingConfig)
variable {src dst ty off : Nat} {place : Place}
variable {solo : Bool}
open HayateRustUllbcHeap (Root)
open HayateRustUllbcEffects (Change)
open HayateRustUllbcEffects (base destination follow store_away Path)
open HayateRustUllbcWriteback (Updates)
variable {key : Bool} {cs : List Change} {c : Change} {loans : List Path}
    {loc : Root} {more : List Nat}
def offShield (key : Bool) (keep : List Nat) (addr : Option Addr) :=
  (addr.bind base).any (fun r => !(shield key keep r))

def allowedWrite (key : Bool) (keep : List Nat) (mem : Heap) (xs : List Datum) (c : Change) :=
  offShield key keep (destination mem xs c)

def allowedLoan (key : Bool) (keep : List Nat) (mem : Heap) (xs : List Datum) (p : Path) :=
  offShield key keep ((follow mem xs p).bind Datum.target) = true

theorem shield_effect (ok : HayateRustUllbcEffects.apply mem xs middle c = some after)
    (check : allowedWrite key keep mem xs c = true) : Shielded key keep middle after := by
  obtain ⟨ptr,dest,store⟩ := changed ok
  intro r hold
  apply store_away store
  left
  intro found
  simp [allowedWrite,offShield,dest,found,hold] at check

theorem shield_effects (ok : cs.foldlM (HayateRustUllbcEffects.apply mem xs) middle = some after)
    (check : cs.all (allowedWrite key keep mem xs) = true) : Shielded key keep middle after := by
  induction cs generalizing middle with
  | nil => cases ok; exact Shielded.refl _ _ _
  | cons c cs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid,first,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp check
    exact (shield_effect first head).trans (ih rest tail)

theorem shield_loans (changes : Updates mem xs post loans cs)
    (ok : ∀ p ∈ loans, allowedLoan key keep mem xs p) :
    cs.all (allowedWrite key keep mem xs) = true := by
  induction changes with
  | nil => rfl
  | @cons path c ps cs head _ ih =>
    obtain ⟨a,v,ref,_,rfl⟩ := head
    exact Bool.and_eq_true_iff.mpr
      ⟨ok path List.mem_cons_self,ih (fun p h => ok p (List.mem_cons_of_mem _ h))⟩

theorem shield_local (check : cs.all (Parents.localWrite (fun d => !(keep.contains d)) mem xs) = true) :
    cs.all (allowedWrite key keep mem xs) = true := by
  apply List.all_eq_true.mpr
  intro c h
  have ok := List.all_eq_true.mp check c h
  unfold Parents.localWrite at ok
  split at ok <;> try contradiction
  rename_i d found
  rw [allowedWrite,offShield,found]
  exact ok

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
