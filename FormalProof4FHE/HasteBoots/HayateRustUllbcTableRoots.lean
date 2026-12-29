module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcTableArguments

@[expose] public section
/-!
# Keep the caller's heap and table arguments through local moves
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcTableRoots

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
open HayateRustUllbcConditions (source_mem)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcTableSize (Size cases_table at_batch)
open HayateRustUllbcMirror (Mirror)
open HayateRustUllbcTableState (early)
open HayateRustUllbcRvalue (borrow)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {n j i k d fuel depth : Nat}
    {mem after out : Heap} {s t : S} {req : Request} {inv : Invocation} {bb : BasicBlock}
    {p : Local} {orders : Order S} {env h : Handler S} {cleanup : Dispose}
    {a b : Address} {xs : List Datum} {r : Next S} {ev : Option Receipt}
variable {m b₀ init : Heap} {v : Datum} {base : Root}
/-- The four parameter slots and every location outside this frame.
    The iteration and closure temporaries may be replaced freely. -/
def fixed : Root → Prop
  | .localSlot d => 1 ≤ d ∧ d ≤ 4
  | _ => True

def Same (mem after : Heap) := ∀ r, fixed r → after r = mem r
theorem Same.refl (mem : Heap) : Same mem mem := fun _ _ => rfl

theorem Same.trans (ab : Same mem after) (bc : Same after out) : Same mem out :=
  fun r h => (bc r h).trans (ab r h)

theorem Same.put (ab : Same mem after) (skip : ¬fixed (.localSlot i)) (v : Datum) :
    Same mem (replace after (.localSlot i) v) := by
  intro r hit
  have ne : r ≠ .localSlot i := fun he => skip (he ▸ hit)
  rw [replace,ite_eq_right ne]
  exact ab _ hit

theorem Same.arguments (ab : Same (enter tablePaths.id mem xs) after)
    (arity : xs.length = (sourceBody tablePaths.id).arity) (pos : xs[k]? = some v) :
    after (.localSlot (k+1)) = value push v := by
  have lt := (List.getElem?_eq_some_iff.mp pos).choose
  rw [arity] at lt
  change k < 4 at lt
  exact (ab _ (by change 1 ≤ k+1 ∧ k+1 ≤ 4; omega)).trans (argument arity pos)

theorem Same.outer (ab : Same (enter tablePaths.id mem xs) after) : Mirror mem after := by
  intro r
  rw [ab (push r) (by cases r <;> trivial)]
  exact mirror tablePaths.id mem xs r
theorem Same.of_parts
    (outer : ∀ r, HayateRustUllbcRelocate.outer r = true → after r = mem r)
    (one : after (.localSlot 1) = mem (.localSlot 1))
    (two : after (.localSlot 2) = mem (.localSlot 2))
    (three : after (.localSlot 3) = mem (.localSlot 3))
    (four : after (.localSlot 4) = mem (.localSlot 4)) :
    Same mem after := by
  intro r hit
  cases r with
  | localSlot i =>
    change 1 ≤ i ∧ i ≤ 4 at hit
    have which : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases which with rfl|rfl|rfl|rfl <;> assumption
  | _ => exact outer _ rfl

theorem length_same (ok : Loaded mem n)
    (ran : block h cleanup tablePaths.id lengthBlock mem s = some r) : Same mem r.heap := by
  obtain ⟨a,loaded⟩ := ok
  rw [block,HayateRustUllbcTableRange.length_body loaded] at ran
  cases ran
  apply Same.of_parts <;> try rfl
  intro root off
  cases root <;> first | rfl | contradiction

theorem range_same (slot : mem (.localSlot 7) = .bits n)
    (ran : block (handler (libraryFor p orders env) cleanup fuel depth)
      cleanup tablePaths.id rangeBlock mem s = some r) : Same mem r.heap := by
  rw [block,HayateRustUllbcTableRange.range_body slot] at ran
  cases ran
  apply Same.of_parts <;> try rfl
  intro root off
  cases root <;> first | rfl | contradiction
theorem preserved (hit : bb ∈ (sourceBody tablePaths.id).blocks)
    (size : Size n (some bb.number) mem)
    (ran : block (handler (libraryFor p orders env) cleanup fuel depth)
      cleanup tablePaths.id bb mem s = some r)
    (pc : r.pc = some j) (small : j ≤ 4) : Same mem r.heap := by
  have before := early hit ran pc small
  rcases cases_table hit with rfl|rfl|rfl|rfl
  · exact length_same (n := n) size ran
  · exact range_same (n := n) size ran
  · obtain ⟨_,_,_,_,exit⟩ := completed ran
    have next : r.pc = some 6 := (Prod.mk.inj (Option.some.inj exit)).1.symm
    cases pc.symm.trans next
    omega
  · change 6 ≤ 4 at before
    omega
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcTableRoots
