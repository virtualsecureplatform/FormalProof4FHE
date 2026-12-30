module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcExecute
public import FormalProof4FHE.HasteBoots.HayateRustLeave

@[expose] public section
/-!
# Recover raw Rust assertions, branch operands and return tags from the source heap
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBranchReads

open HayateRustUllbc (BasicBlock Operand End Panic)
open HayateRustUllbcHeap (Datum Heap operand)
open HayateRustSource (sourceBody count methods)
open HayateRustMir (Register)
open HayateRustUllbcExit (Dispose readBits checked leave success choose)
open HayateRustUllbcConditions (passes)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k d n : Nat} {test : Operand} {mem out : Heap}
    {expect : Bool} {why : Panic} {bb : BasicBlock} {pc : Option Nat}
    {r tags : Register} {cleanup : Dispose}
theorem present {x v : Datum} (seen : x.present = some v) : x = v := by
  cases x <;> cases seen <;> rfl

theorem read_slot (direct : test.direct = some d) (ok : readBits mem test = some (n,out)) :
    mem (.localSlot d) = .bits n := by
  obtain ⟨v,seen,val,_⟩ := HayateRustUllbcExit.bits ok
  have same : (mem (.localSlot d)).present = some v := by
    cases test with
    | lit => contradiction
    | copy p | move p =>
      cases p <;> try contradiction
      cases direct
      exact seen
  rw [present same]
  cases v <;> cases val <;> rfl
theorem guard_slot (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (e : bb.exit = .check test expect why j k) :
    ∃ slot ty, test = .move (.slot slot ty) := by
  have h := (Bool.and_eq_true_iff.mp (HayateRustUllbcWords.checked top hit)).2
  unfold HayateRustUllbcWords.guardSite at h
  rw [e] at h
  cases test with
  | move p =>
    cases p <;> try exact ⟨_,_,rfl⟩
    all_goals cases HayateRustAssertSites.lookup i bb.number <;> contradiction
  | _ => cases HayateRustAssertSites.lookup i bb.number <;> contradiction

theorem selected (n fallback : Nat) (cases : List (Nat × Nat)) :
    choose n fallback cases = (HayateRustLeave.select n cases).getD fallback := by
  induction cases with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨x,d⟩
    simp only [choose,HayateRustLeave.select]
    split
    · rfl
    · exact ih

theorem return_tag (ok : leave cleanup true mem .ret = some (pc,out)) :
    (mem (.localSlot 0)).tag = some 0 := by
  obtain ⟨_,_,v,seen,val⟩ := HayateRustUllbcExit.checked_return ok
  rw [present seen]
  unfold success at val
  split at val
  · rfl
  · contradiction
/-- At each conditional transfer only the actual source operand
    matters. Unread slots may contain stale or moved values. -/
def Agrees (i : Nat) (mem : Heap) (r tags : Register) : End → Prop
  | .check x .. => ∀ d n, x.direct = some d → mem (.localSlot d) = .bits n → r d = n
  | .bool x .. | .switchInt x .. =>
    ∀ d n, x.direct = some d → mem (.localSlot d) = .bits n → tags d = n
  | .ret => checked i = true → ∀ n, (mem (.localSlot 0)).tag = some n → tags 0 = n
  | _ => True

theorem assertion (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (e : bb.exit = .check test expect why j k)
    (ok : leave cleanup (checked i) mem bb.exit = some (pc,out))
    (agree : Agrees i mem r tags bb.exit) :
    passes r bb.exit := by
  obtain ⟨d,ty,rfl⟩ := guard_slot top hit e
  rw [e] at ok agree ⊢
  exact agree d _ rfl (read_slot rfl (HayateRustUllbcExit.asserted ok).2)

theorem branch (hit : bb ∈ (sourceBody i).blocks) (e : bb.exit = .bool test j k)
    (ok : leave cleanup (checked i) mem bb.exit = some (pc,out))
    (agree : Agrees i mem r tags bb.exit) :
    ∃ d, test.direct = some d ∧ pc = some (if tags d = 0 then k else j) := by
  obtain ⟨d,dir,_⟩ := HayateRustUllbcAlignment.branch hit e
  rw [e] at ok agree
  refine ⟨d,dir,?_⟩
  rcases HayateRustUllbcExit.branch ok with ⟨got,rfl⟩|⟨got,rfl⟩ <;>
    rw [agree d _ dir (read_slot dir got)] <;> rfl

theorem switch {cases : List (Nat × Nat)}
    (hit : bb ∈ (sourceBody i).blocks) (e : bb.exit = .switchInt test cases j)
    (ok : leave cleanup (checked i) mem bb.exit = some (pc,out))
    (agree : Agrees i mem r tags bb.exit) :
    ∃ d, test.direct = some d ∧
      pc = some ((HayateRustLeave.select (tags d) cases).getD j) := by
  obtain ⟨d,dir,_⟩ := HayateRustUllbcAlignment.switch hit e
  rw [e] at ok agree
  obtain ⟨b,got,rfl⟩ := HayateRustUllbcExit.switch ok
  refine ⟨d,dir,?_⟩
  rw [agree d _ dir (read_slot dir got), selected]

theorem returned (top : i < count)
    (ok : leave cleanup (checked i) mem .ret = some (pc,out))
    (agree : Agrees i mem r tags .ret) (check : (methods i).checked = true) : tags 0 = 0 := by
  have eq := (HayateRustUllbcExit.same top).trans check
  rw [eq] at ok
  exact agree eq 0 (return_tag ok)
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBranchReads
