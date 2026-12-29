module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcSeparate

@[expose] public section
/-!
# Follow a Result through the actual moves and discriminant reads
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGuardMoves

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
theorem original (src : test.direct = some d) (ok : take mem test = some (v,out)) :
    mem (.localSlot d) = v := by
  apply present
  have got := HayateRustUllbcMove.original ok
  cases test with
  | lit => contradiction
  | move p | copy p =>
    cases p <;> try contradiction
    cases src
    exact got
theorem transferred (same : follow d st = some k) (ok : step mem st = some out) :
    out (.localSlot k) = mem (.localSlot d) := by
  unfold follow at same
  split at same
  · rename_i apart
    cases same
    exact kept apart ok
  split at same <;> try contradiction
  rename_i dest arg _
  split at same <;> try contradiction
  rename_i h
  rw [step,assign] at ok
  obtain ⟨⟨_,_⟩,value,wrote⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v,casted,write⟩ := Option.bind_eq_some_iff.mp wrote
  rw [assigned same write]
  rw [ascribe,h.2] at casted
  cases casted
  exact (original h.1 value).symm

theorem followed (plan : xs.foldlM follow d = some k)
    (body : xs.foldlM step mem = some out) : out (.localSlot k) = mem (.localSlot d) := by
  induction xs generalizing d mem with
  | nil => cases plan; cases body; rfl
  | cons st rest ih =>
    rw [List.foldlM_cons] at body plan
    obtain ⟨_,start,tail⟩ := Option.bind_eq_some_iff.mp plan
    obtain ⟨_,first,last⟩ := Option.bind_eq_some_iff.mp body
    exact (ih tail last).trans (transferred start first)
theorem tag_one (bad : failed v = true) : v.tag = some 1 := by
  unfold failed at bad
  split at bad <;> first | contradiction | rfl

theorem extracted (plan : extracts d k st = true) (ok : step mem st = some out)
    (bad : failed (mem (.localSlot d)) = true) : out (.localSlot k) = .bits 1 := by
  unfold extracts at plan
  split at plan <;> try contradiction
  rename_i dest src
  obtain ⟨toSlot,fromSlot⟩ := Bool.and_eq_true_iff.mp plan
  rw [step,assign] at ok
  obtain ⟨⟨val,after⟩,value,wrote⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v,casted,write⟩ := Option.bind_eq_some_iff.mp wrote
  rw [assigned (beq_iff_eq.mp toSlot) write]
  cases casted
  rw [evaluate] at value
  obtain ⟨x,load,value⟩ := Option.bind_eq_some_iff.mp value
  have loc : (mem (.localSlot d)).present = some x := by
    have eq := beq_iff_eq.mp fromSlot
    cases src <;> try contradiction
    cases eq
    exact load
  rw [← present loc,tag_one bad] at value
  cases value
  rfl
theorem observed (plan : reads d k xs = true) (ok : xs.foldlM step mem = some out)
    (bad : failed (mem (.localSlot d)) = true) : out (.localSlot k) = .bits 1 := by
  induction xs generalizing mem with
  | nil => contradiction
  | cons st rest ih =>
    rw [reads] at plan
    rw [List.foldlM_cons] at ok
    obtain ⟨next,start,tail⟩ := Option.bind_eq_some_iff.mp ok
    split at plan
    · rename_i hit
      exact (preserved plan tail).trans (extracted hit start bad)
    obtain ⟨same,more⟩ := Bool.and_eq_true_iff.mp plan
    exact ih more tail (by rw [kept same start,bad])

theorem set_error (writes : setsError st = true) (ok : step mem st = some out) :
    failed (out (.localSlot 0)) = true := by
  unfold setsError at writes
  split at writes <;> try contradiction
  rw [step,assign] at ok
  obtain ⟨⟨_,_⟩,value,wrote⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v,casted,write⟩ := Option.bind_eq_some_iff.mp wrote
  rw [assigned (beq_iff_eq.mp writes) write]
  cases casted
  rw [evaluate] at value
  obtain ⟨⟨_,_⟩,_,value⟩ := Option.bind_eq_some_iff.mp value
  obtain ⟨_,tag,eq⟩ := Option.bind_eq_some_iff.mp value
  cases tag
  cases eq
  rfl

theorem wrote_error (plan : writesError xs = true) (ok : xs.foldlM step mem = some out) :
    failed (out (.localSlot 0)) = true := by
  induction xs generalizing mem with
  | nil => contradiction
  | cons st rest ih =>
    rw [writesError] at plan
    rw [List.foldlM_cons] at ok
    obtain ⟨next,start,tail⟩ := Option.bind_eq_some_iff.mp ok
    split at plan
    · rename_i hit
      rw [preserved plan tail,set_error hit start]
    exact ih plan tail
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGuardMoves
