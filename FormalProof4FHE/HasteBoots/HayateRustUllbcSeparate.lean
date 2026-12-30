module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGuardBlocks

@[expose] public section
/-!
# Prove slot preservation for non-aliasing cleanup writes and read-only expressions
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcSeparate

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
theorem base_ne (apart : separate d p = true) (got : address mem p = some addr) :
    base addr ≠ some (.localSlot d) := by
  induction p generalizing addr with
  | slot k ty =>
    cases got
    simp only [separate,bne_iff_ne] at apart
    simp [base,Ne.symm apart]
  | field p _ _ _ ih =>
    rw [address] at got
    obtain ⟨a,read,eq⟩ := Option.bind_eq_some_iff.mp got
    cases eq
    exact ih (addr := a) apart read
  | _ => contradiction
theorem writing (apart : separate d p = true) (wrote : write mem p v = some out) :
    out (.localSlot d) = mem (.localSlot d) := by
  rw [write] at wrote
  obtain ⟨addr,got,ok⟩ := Option.bind_eq_some_iff.mp wrote
  exact store_away ok (.inl (base_ne apart got))

theorem taking (apart : avoids d test = true) (read : take mem test = some (v,out)) :
    out (.localSlot d) = mem (.localSlot d) := by
  rw [take] at read
  obtain ⟨x,_,ok⟩ := Option.bind_eq_some_iff.mp read
  cases test with
  | move =>
    obtain ⟨_,wrote,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact writing apart wrote
  | _ => cases ok; rfl

theorem read_only (safe : nonmoving test = true) (read : take mem test = some (v,out)) :
    out = mem := by
  rw [take] at read
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp read
  cases test <;> first | contradiction | cases ok; rfl

theorem borrowed {src : Place} (safe : nonmoving test = true)
    (got : HayateRustUllbcRvalue.borrow mem src test = some (v,out)) : out = mem := by
  rw [HayateRustUllbcRvalue.borrow] at got
  obtain ⟨a,_,got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨⟨x,after⟩,read,ok⟩ := Option.bind_eq_some_iff.mp got
  have same := read_only safe read
  subst after
  dsimp only at ok
  split at ok <;> try contradiction
  · cases ok; rfl
  split at ok
  · split at ok <;> cases ok; rfl
  cases ok
  rfl
theorem untouched (pure : safe rhs = true) (ok : evaluate mem rhs = some (v,out)) :
    out = mem := by
  cases rhs <;> try contradiction
  case «use» => exact read_only pure ok
  case ref => exact borrowed pure ok
  case discriminant =>
    rw [evaluate] at ok
    obtain ⟨_,_,got⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp got
    cases eq
    rfl
  case aggregate form args =>
    cases args <;> try contradiction
    rw [evaluate,takeAll] at ok
    simp only [Option.bind_eq_bind,Option.bind_some] at ok
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    rfl
theorem kept (apart : keeps d st = true) (ok : step mem st = some out) :
    out (.localSlot d) = mem (.localSlot d) := by
  cases st with
  | live k | dead k =>
    cases ok
    exact away (by simp [bne_iff_ne.mp apart])
  | mention => cases ok; rfl
  | assign p rhs =>
    obtain ⟨sep,safe⟩ := Bool.and_eq_true_iff.mp apart
    rw [step,assign] at ok
    obtain ⟨⟨_,next⟩,ev,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,wrote⟩ := Option.bind_eq_some_iff.mp h
    have eq := untouched safe ev
    subst next
    exact writing sep wrote

theorem preserved (all : xs.all (keeps d) = true) (ok : xs.foldlM step mem = some out) :
    out (.localSlot d) = mem (.localSlot d) := by
  induction xs generalizing mem with
  | nil => cases ok; rfl
  | cons st rest ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨_,start,last⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp all
    exact (ih tail last).trans (kept first start)
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcSeparate
