module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcDelegation
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLength

@[expose] public section
/-!
# Characterize every normal prepared or wrapper return at arbitrary fuel
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcMethod

open HayateRustUllbc HayateRustUllbcHeap
open HayateRustUllbcCall (Service)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcConditions (source)
open HayateRustUllbcFrame (Image enter)
open HayateRustCalls (Call)
open HayateRustAccepted (Surface)
open HayateRustPrepared (demo prepared)
open HayateRustSource (sourceBody)
open HayateRustUllbcPublic
open HayateRustUllbcCall (Reply Request)
open HayateRustUllbcExecute (invoke)
open HayateRustUllbcExecute (run)
open HayateRustUllbcDispatch
open HayateRustUllbcResume (fixed query advance resume)
open HayateRustUllbcFrame (layout)
open HayateRustUllbcReborrow
open HayateRustUllbcReborrow (complete)
open HayateRustUllbcForward
open HayateRustUllbcGate (selected branch)
open HayateRustUllbcDelegation (five)
open HayateRustUllbcLength (exactLength budget)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {s : Surface} {a : Call α} {i fuel : Nat}
variable {x : Input} {mem : Heap} {v : Datum}
variable {next : Check} {reply : Answer} {wrapper : Bool}
def cost (s : Surface) := if s = .direct16 then 2 else 5

theorem wrapper_length (s : Surface) :
    exactLength (demo s) 2 (some 0) = true := by cases s <;> decide +kernel

theorem prepared_length (s : Surface) :
    exactLength (prepared s) (cost s) (some 0) = true := by cases s <;> decide +kernel

theorem answer_iff : reply.normal = some v ↔ reply = .accepted ∧ v = unitResult := by
  refine ⟨answer,?_⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem wrapped :
    execute next s true fuel a x = some v ↔
      2 ≤ fuel ∧ forward next s x = .accepted ∧ v = unitResult := by
  have eq : execute next s true fuel a x = some v ↔
      2 ≤ fuel ∧ execute next s true 2 a x = some v := budget (wrapper_length s)
  rw [eq,wrapper_two,answer_iff]

theorem full :
    execute next s false (cost s) a x =
      if x.valid s then (verify next s x).normal else none := by
  by_cases one : s = .direct16
  · subst s
    exact direct_two
  · rw [cost,ite_eq_right one]
    exact five one

theorem served :
    execute next s false fuel a x = some v ↔
      cost s ≤ fuel ∧ x.valid s = true ∧ verify next s x = .accepted ∧ v = unitResult := by
  have eq : execute next s false fuel a x = some v ↔
      cost s ≤ fuel ∧ execute next s false (cost s) a x = some v := budget (prepared_length s)
  rw [eq,full]
  cases x.valid s <;> simp [answer_iff]
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcMethod
