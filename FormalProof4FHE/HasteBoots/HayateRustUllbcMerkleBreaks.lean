module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleTests

@[expose] public section
/-!
# Show that neither premature break can reach a true Merkle return
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleBreaks

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End Step Operand Place)
open HayateRustUllbcHeap (Datum Heap Root Address)
open HayateRustUllbcRvalue (step assign evaluate)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcCall (Reply Request prepare)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcDriver (Handler Receipt call invoke block run Next)
open HayateRustUllbcStack (Frame Imports handler)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcTableServices (Eval helpers)
open HayateRustUllbcSliceServices (install)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcMove (take)
open HayateRustUllbcStore (replace)
open HayateRustUllbcRelocate (value push address map_eq)
open HayateRustUllbcMirror (enter mirror Mirror)
open HayateRustUllbcBranchReads (read_slot)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcGroupFields (edit edited)
open HayateRustUllbcTableBorrows (reborrow)
open HayateRustUllbcMerkleEntry
open HayateRustUllbcMerkleDepth (reject empty mismatch finished_early checked_depth)
open HayateRustUllbcMerkleEmpty (service checked_nonempty)
open HayateRustUllbcMerkleLengths (word_ne checked_length)
open HayateRustUllbcMerkleCursor
open HayateRustUllbcMerkleTests
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k n d u fuel depth gas : Nat} {bb : BasicBlock} {inv : Invocation}
    {s t : S} {base mem post after out : Heap} {r : Next S} {pc : Option Nat}
    {lib : Imports S} {cleanup : Dispose} {h env : Handler S} {p : Local}
    {orders : Order S} {eval : Eval} {req : Request} {cur : Heap}
    {x y z : Nat} {v : Datum} {addr : Address}
variable {l : Layout}
theorem jump18 (c : Cursor base l k mem)
    (ran : block h cleanup method (raw 18) mem s = some r) :
    r.pc = some 21 ∧ Cursor base l k r.heap := by
  cases ran
  refine ⟨rfl,c.keep _ ?_ c.root c.height c.ids c.leaves c.proof c.limit c.index⟩
  intro root
  refine Eq.trans ?_ (c.image root)
  cases root <;> rfl

theorem jump26 (c : Cursor base l k mem)
    (ran : block h cleanup method (raw 26) mem s = some r) :
    r.pc = some 21 ∧ Cursor base l k r.heap := by
  cases ran
  refine ⟨rfl,c.keep _ ?_ c.root c.height c.ids c.leaves c.proof c.limit c.index⟩
  intro root
  refine Eq.trans ?_ (c.image root)
  cases root <;> rfl

theorem jump22 (c : Cursor base l k mem)
    (ran : block h cleanup method (raw 22) mem s = some r) :
    r.pc = some 26 ∧ Cursor base l k r.heap := by
  cases ran
  refine ⟨rfl,c.keep _ ?_ c.root c.height c.ids c.leaves c.proof c.limit c.index⟩
  intro root
  refine Eq.trans ?_ (c.image root)
  cases root <;> rfl

theorem jump36 (c : Cursor base l k mem)
    (ran : block h cleanup method (raw 36) mem s = some r) :
    r.pc = some 26 ∧ Cursor base l k r.heap := by
  cases ran
  refine ⟨rfl,c.keep _ ?_ c.root c.height c.ids c.leaves c.proof c.limit c.index⟩
  intro root
  refine Eq.trans ?_ (c.image root)
  cases root <;> rfl

theorem jump37 (c : Cursor base l k mem)
    (ran : block h cleanup method (raw 37) mem s = some r) :
    r.pc = some 33 ∧ Cursor base l k r.heap := by
  cases ran
  refine ⟨rfl,c.keep _ ?_ c.root c.height c.ids c.leaves c.proof c.limit c.index⟩
  intro root
  refine Eq.trans ?_ (c.image root)
  cases root <;> rfl

theorem jump28 (c : Cursor base l k mem)
    (ran : block h cleanup method (raw 28) mem s = some r) :
    r.pc = some 33 ∧ Cursor base l k r.heap := by
  cases ran
  refine ⟨rfl,c.keep _ ?_ c.root c.height c.ids c.leaves c.proof c.limit c.index⟩
  intro root
  refine Eq.trans ?_ (c.image root)
  cases root <;> rfl
theorem exit_check (c : Cursor base l k mem) (ok : Accept h cleanup gas (some 21) mem s) :
    k = l.ids.length ∧ ∃ n after t, Cursor base l k after ∧ Accept h cleanup n (some 30) after t := by
  obtain ⟨n,r,_,ran,tail⟩ := proceed ok
  obtain ⟨go,c,x,y⟩ := measure_exit c ran
  rw [go] at tail
  obtain ⟨n,r,_,ran,tail⟩ := proceed tail
  obtain ⟨go,c⟩ := complete c x y ran
  rw [go] at tail
  split at tail
  · exact (finished_early tail).elim
  exact ⟨by omega,n,r.heap,r.state,c,tail⟩

theorem interrupted (c : Cursor base l k mem) (lt : k < l.ids.length)
    (ok : Accept h cleanup gas (some 26) mem s) : False := by
  obtain ⟨_,r,_,ran,tail⟩ := proceed ok
  obtain ⟨go,c⟩ := jump26 c ran
  rw [go] at tail
  exact Nat.ne_of_lt lt (exit_check c tail).1

theorem too_large (c : Cursor base l k mem) (lt : k < l.ids.length)
    (ok : Accept h cleanup gas (some 22) mem s) : False := by
  obtain ⟨_,r,_,ran,tail⟩ := proceed ok
  obtain ⟨go,c⟩ := jump22 c ran
  rw [go] at tail
  exact interrupted c lt tail

theorem unordered (c : Cursor base l k mem) (lt : k < l.ids.length)
    (ok : Accept h cleanup gas (some 36) mem s) : False := by
  obtain ⟨_,r,_,ran,tail⟩ := proceed ok
  obtain ⟨go,c⟩ := jump36 c ran
  rw [go] at tail
  exact interrupted c lt tail
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleBreaks
