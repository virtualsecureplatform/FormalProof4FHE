module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGuardMoves

@[expose] public section
/-!
# Preserve return values during cleanup, including moves out of aggregate fields
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGuardTail

open HayateRustSource (sourceBody siteHooks releaseLayout count resultImplementation ResultOp)
open HayateRustUllbc (BasicBlock Invocation Target Operand)
open HayateRustUllbcCall (Function Request Reply prepare)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcExit (checked success Dispose)
open HayateRustUllbcDriver (Handler Receipt invoke answer)
open HayateRustUllbcStack (Imports Child handler children)
open HayateRustUllbcResult
open HayateRustUllbcTargets (index)
open HayateRustUllbcInput (Input call)
open HayateRustUllbcProjection (regular)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcResultSites
open HayateRustUllbcStore (write replace root_eq)
open HayateRustUllbcMove (takeAll take)
open HayateRustSource (returnNeeds ReturnNeed equivalentDecls)
open HayateRustUllbc (End Step Value Place)
open HayateRustUllbcRvalue (step assign evaluate ascribe)
open HayateRustUllbcProjection (Hook)
open HayateRustUllbcHeap (Root address operand read)
open HayateRustUllbcExit (leave choose drop readBits)
open HayateRustUllbcDriver (Next block)
open HayateRustUllbcGuards
open HayateRustUllbcProjection (callee)
open HayateRustMir (Instruction Poll SiteRef)
open HayateRustUllbcGuardBlocks
open HayateRustUllbcEffects (base store_away)
open HayateRustUllbcStore (store away)
open HayateRustUllbcHeap (Address)
open HayateRustUllbcSeparate
open HayateRustUllbcResultCall (assigned)
open HayateRustUllbcGuardMoves (followed observed wrote_error)
open HayateRustUllbcReplay (Good completed)
open HayateRustUllbcEffects (effects Change)
open HayateRustUllbcBranchReads (read_slot)
open HayateRustUllbcResultLaws (no_error)
open HayateRustUllbcConditions (source_mem source_number)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k d n u : Nat} {bb : BasicBlock} {inv : Invocation}
    {req : Request} {mem after out : Heap} {s t : S} {ev : Option Receipt}
variable {op : ResultOp} {f : Payload} {lib : Imports S} {cleanup : Dispose}
    {fuel depth id : Nat}
variable {p : Place} {v : Datum} {test : Operand} {st : Step} {rhs : Value} {xs : List Step}
    {e : End} {pc : Option Nat} {result : Next S} {h : Handler S}
variable {how : Poll} {ref : SiteRef} {job : Option SiteRef} {b : Bool}
variable {addr : Address} {values : List Datum}
variable {before final : Heap} {gas : Nat}
def later (i : Nat) : Option Nat → Heap → Prop
  | none, mem => Good i none mem
  | some j, mem => holds mem (need i j)
/-- Drop glue may change memory, subject to preserving the caller's
    return slot. Moving the dropped place is treated separately. -/
def SafeDrop (cleanup : Dispose) : Prop :=
  ∀ ⦃id mem v changes out⦄, cleanup id mem v = some changes →
    effects mem [v] changes = some out → out (.localSlot 0) = mem (.localSlot 0)

def discard : Dispose := fun _ _ _ => some []

theorem discard_safe : SafeDrop discard := by
  intro _ _ _ _ _ h eff
  cases h
  cases eff
  rfl

theorem dropped (safe : SafeDrop cleanup) (sep : separate 0 p = true)
    (ok : drop cleanup mem p id = some out) : out (.localSlot 0) = mem (.localSlot 0) := by
  rw [drop] at ok
  obtain ⟨⟨_,_⟩,moved,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,glue,eff⟩ := Option.bind_eq_some_iff.mp ok
  exact (safe glue eff).trans (taking (test := .move p) sep moved)

theorem reading (sep : avoids d test = true) (ok : readBits mem test = some (n,out)) :
    out (.localSlot d) = mem (.localSlot d) := by
  obtain ⟨_,_,_,read⟩ := HayateRustUllbcExit.bits ok
  exact taking sep read
theorem selected {arms : List (Nat × Nat)} (n : Nat) (fallback : need i j = .ok 0)
    (cases : arms.all (fun a => need i a.2 == .ok 0) = true) :
    need i (choose n j arms) = .ok 0 := by
  induction arms with
  | nil => exact fallback
  | cons a xs ih =>
    obtain ⟨_,_⟩ := a
    obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp cases
    rw [choose]
    split
    · exact beq_iff_eq.mp first
    exact ih tail

theorem pulled (rule : need i j = .ok 0) (next : later i (some j) out)
    (eq : out (.localSlot 0) = mem (.localSlot 0)) :
    success (mem (.localSlot 0)) = true := by
  rw [later,rule] at next
  rw [← eq]
  exact next
theorem accepted (safe : SafeDrop cleanup) (plan : tail i e = true)
    (ran : HayateRustUllbcDriver.call h i k s mem e = some (after,t,ev))
    (ok : leave cleanup false after e = some (pc,out)) (next : later i pc out) :
    success (mem (.localSlot 0)) = true := by
  cases e <;> try contradiction
  case ret =>
    cases ran
    rw [leave] at ok
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact next rfl plan
  case jump =>
    cases ran
    cases ok
    exact pulled (beq_iff_eq.mp plan) next rfl
  case drop =>
    cases ran
    rw [leave] at ok
    obtain ⟨_,done,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨sep,target⟩ := Bool.and_eq_true_iff.mp plan
    exact pulled (beq_iff_eq.mp target) next (dropped safe sep done)
  case bool =>
    cases ran
    simp only [tail,Bool.and_eq_true,beq_iff_eq] at plan
    obtain ⟨⟨sep,yes⟩,no⟩ := plan
    rcases HayateRustUllbcExit.branch ok with ⟨read,rfl⟩|⟨read,rfl⟩
    · exact pulled no next (reading sep read)
    exact pulled yes next (reading sep read)
  case switchInt =>
    cases ran
    simp only [tail,Bool.and_eq_true,beq_iff_eq] at plan
    obtain ⟨⟨sep,default⟩,arms⟩ := plan
    obtain ⟨n,read,rfl⟩ := HayateRustUllbcExit.switch ok
    exact pulled (selected n default arms) next (reading sep read)
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGuardTail
