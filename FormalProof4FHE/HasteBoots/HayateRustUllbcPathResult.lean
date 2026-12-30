module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcVectorWrites

@[expose] public section
/-!
# Reconstruct the Merkle Boolean reply from the checked return slot
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathResult

open HayateRustSource
open HayateRustUllbcWriteback (reply reply_iff paths Updates)
open HayateRustUllbcHeap (Heap Datum)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcCall (Reply)
open HayateRustUllbcStack (Frame Imports)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcStackReturn (Returned)
open HayateRustCalls (Value)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {i fuel depth d : Nat} {mem post out after changed : Heap}
    {xs : List Datum} {s t : S} {ans : Reply} {v : Datum} {b : Bool}
    {lib : Imports S} {cleanup : Dispose} {req : HayateRustUllbcCall.Request}
    {inv : HayateRustUllbc.Invocation} {ev : Option HayateRustUllbcDriver.Receipt}
/-- These three methods do not export mutable arguments. -/
abbrev ReadOnly (i : Nat) :=
  i = multiPath.id ∨ i = tableLeaves.id ∨ i = tableBlock.id

theorem clean (method₀ : ReadOnly i) : paths i = [] := by
  rcases method₀ with rfl|rfl|rfl <;> decide +kernel

theorem returned (method₀ : ReadOnly i)
    (ret : reply i mem xs post = some ans) :
    ans.changes = [] := by
  have ok := (reply_iff.mp ret).2
  rw [clean method₀] at ok
  exact (Option.some.inj (HayateRustUllbcWriteback.updates_iff.mpr ok)).symm

theorem unchanged (method₀ : ReadOnly i)
    (ret : Returned lib cleanup fuel depth i s after req inv out t ev d post changed ans) :
    changed = after := by
  have ok := ret.updates
  rw [returned method₀ ret.frame.returned] at ok
  exact (Option.some.inj ok).symm

theorem exported (method₀ : ReadOnly i)
    (result : (post (.localSlot 0)).present = some (value push v)) :
    reply i mem xs post = some ⟨v,[]⟩ := by
  rw [reply_iff,clean method₀]
  exact ⟨result,.nil⟩

def observe (seen : List (Value α)) : Option Reply :=
  match seen.getLast? with
  | some (.flag ok) => some ⟨.bits ok.toNat,[]⟩
  | _ => none

def Output (post : Heap) (val : Value α) :=
  ∃ b : Bool, post (.localSlot 0) = .bits b.toNat ∧ val = .flag b

theorem vote {val : Value α} (h : Output post val) :
    post (.localSlot 0) = .bits val.tag := by
  obtain ⟨b,read,rfl⟩ := h
  exact read

theorem replay {val : Value α} (seen : List (Value α)) (ok : Output post val) :
    observe (seen ++ [val]) = reply multiPath.id mem xs post := by
  obtain ⟨b,read,rfl⟩ := ok
  have last : (seen ++ [Value.flag b]).getLast? = some (.flag b) := by simp
  rw [observe,last]
  exact (exported (post := post) (.inl rfl) (v := .bits b.toNat) (by rw [read]; rfl)).symm
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathResult
