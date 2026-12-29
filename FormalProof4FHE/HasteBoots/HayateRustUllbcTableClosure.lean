module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcTableRange

@[expose] public section
/-!
# Preserve the table iterator while moving captures into the Rayon closure
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcTableClosure

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation Place Step Operand)
open HayateRustUllbcHeap (Datum Heap Address Root read)
open HayateRustUllbcStore (replace)
open HayateRustUllbcRelocate (push value address)
open HayateRustUllbcMirror (mirror enter argument)
open HayateRustUllbcConditions (source)
open HayateRustUllbcWorkerInputs (Plan)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcStack (handler)
open HayateRustUllbcDriver (Handler Receipt Next block invoke)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcCall (Request prepare)
open HayateRustUllbcTableInput
open HayateRustUllbcRvalue (step assign)
open HayateRustUllbcMove (take)
open HayateRustUllbcStore (write)
open HayateRustUllbc (Value)
open HayateRustUllbcDriver (call)
open HayateRustUllbcExit (leave)
open HayateRustUllbcMove (takeAll)
open HayateRustUllbcGuards (keeps avoids separate)
open HayateRustUllbcSeparate (taking writing kept)
open HayateRustUllbcTableRange (interval borrowed rangeMem measured converted)
open HayateRustUllbc (Aggregate)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {n j i k d fuel depth : Nat}
    {mem after out : Heap} {s t : S} {req : Request} {inv : Invocation} {bb : BasicBlock}
    {p : Local} {orders : Order S} {env h : Handler S} {cleanup : Dispose}
    {a b : Address} {xs : List Datum} {r : Next S} {ev : Option Receipt}
variable {args : List Operand} {op : Step} {ops : List Step}
theorem operands (safe : args.all (avoids d) = true)
    (moved : takeAll mem args = some (xs,out)) : out (.localSlot d) = mem (.localSlot d) := by
  induction args generalizing mem xs with
  | nil => cases moved; rfl
  | cons hd tail ih =>
    obtain ⟨_,_,_,head,rest,_⟩ := HayateRustUllbcMove.cons moved
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp safe
    exact (ih b rest).trans (taking a head)
def protects (d : Nat) : Step → Bool
  | .assign dst (.aggregate _ args) => separate d dst && args.all (avoids d)
  | other => keeps d other

theorem aggregate {dst : Place} {form : Aggregate}
    (apart : separate d dst = true) (safe : args.all (avoids d) = true)
    (done : step mem (.assign dst (.aggregate form args)) = some out) :
    out (.localSlot d) = mem (.localSlot d) := by
  rw [step,assign,HayateRustUllbcRvalue.evaluate] at done
  obtain ⟨⟨_,_⟩,read,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨⟨_,_⟩,moved,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨_,_,wrote⟩ := Option.bind_eq_some_iff.mp done
  exact (writing apart wrote).trans (operands safe moved)

theorem protected_step (safe : protects d op = true) (done : step mem op = some out) :
    out (.localSlot d) = mem (.localSlot d) := by
  unfold protects at safe
  split at safe
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp safe
    exact aggregate a b done
  · exact kept safe done
theorem protected_slot (safe : ops.all (protects d) = true)
    (done : ops.foldlM step mem = some out) :
    out (.localSlot d) = mem (.localSlot d) := by
  induction ops generalizing mem with
  | nil => cases done; rfl
  | cons op ops ih =>
    rw [List.foldlM_cons] at done
    obtain ⟨_,first,rest⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp safe
    exact (ih b rest).trans (protected_step a first)

theorem batch (slot : mem (.localSlot 5) = interval n)
    (done : batchBlock.body.foldlM step mem = some out) :
    out (.localSlot 5) = interval n :=
  (protected_slot (by decide +kernel) done).trans slot
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcTableClosure
