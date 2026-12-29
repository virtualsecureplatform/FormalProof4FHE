module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleCompare

@[expose] public section
/-!
# Recover a strict increase and a nonwrapping cursor step on each iteration
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleIteration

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
open HayateRustUllbcMerkleBreaks
open HayateRustUllbcMerkleBounds
open HayateRustUllbcMerkleRead
open HayateRustUllbcMerkleCompare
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
theorem increment (c : Cursor base l k mem) (lt : k < l.ids.length)
    (ran : block h cleanup method (raw 33) mem s = some r) :
    r.pc = some 14 ∧ Cursor base l (k+1) r.heap := by
  rw [← c.installed] at ran
  cases ran
  refine ⟨rfl,c.preserve _ ?_ rfl rfl rfl rfl rfl,c.shallow,lt,rfl,?_⟩
  · intro root
    refine Eq.trans ?_ (c.image root)
    cases root <;> rfl
  · exact congrArg Datum.bits
      (HayateRustUllbcLeafCounter.nonwrapping (Nat.lt_of_le_of_lt lt c.valid.count))

/-- Use the first-iteration branch, or recover a strict increase by
    following the predecessor read and the second early break. -/
theorem adjacent (c : Cursor base l k mem) (lt : k < l.ids.length)
    (seen : mem (.localSlot 22) = .bits l.ids[k])
    (ok : Accept h cleanup gas (some 23) mem s) :
    (k > 0 → l.ids[k-1]'(by omega) < l.ids[k]) ∧
    ∃ n after t, n < gas ∧ Cursor base l k after ∧ Accept h cleanup n (some 33) after t := by
  obtain ⟨_,r,h₁,ran,tail⟩ := proceed ok
  obtain ⟨go,c,seen⟩ := has_previous c seen ran
  rw [go] at tail
  split at tail
  · rename_i positive
    obtain ⟨_,r,h₂,ran,tail⟩ := proceed tail
    obtain ⟨go,c,pos,seen⟩ := previous c positive seen ran
    rw [go] at tail
    obtain ⟨_,r,h₃,ran,tail⟩ := proceed tail
    obtain ⟨go,c⟩ := order_check c lt seen pos ran
    rw [go] at tail
    split at tail
    · exact (unordered c lt tail).elim
    rename_i less
    obtain ⟨n,r,h₄,ran,tail⟩ := proceed tail
    obtain ⟨go,c⟩ := jump37 c ran
    rw [go] at tail
    exact ⟨fun _ => Nat.lt_of_not_ge less,n,r.heap,r.state,by omega,c,tail⟩
  rename_i zero
  obtain ⟨n,r,h₂,ran,tail⟩ := proceed tail
  obtain ⟨go,c⟩ := jump28 c ran
  rw [go] at tail
  exact ⟨fun pos => (zero pos).elim,n,r.heap,r.state,by omega,c,tail⟩
theorem iteration (c : Cursor base l k mem) (lt : k < l.ids.length)
    (ok : Accept h cleanup gas (some 17) mem s) :
    l.ids[k] < 2^l.height ∧ (k > 0 → l.ids[k-1]'(by omega) < l.ids[k]) ∧
    ∃ n after t, n < gas ∧ Cursor base l (k+1) after ∧ Accept h cleanup n (some 14) after t := by
  obtain ⟨_,r,h₁,ran,tail⟩ := proceed ok
  obtain ⟨go,c,pos⟩ := current c ran
  rw [go] at tail
  obtain ⟨_,r,h₂,ran,tail⟩ := proceed tail
  obtain ⟨go,c,seen⟩ := range_check c lt pos ran
  rw [go] at tail
  split at tail
  · exact (too_large c lt tail).elim
  rename_i small
  obtain ⟨less,_,_,_,h₃,c,ok⟩ := adjacent c lt seen tail
  obtain ⟨n,r,h₄,ran,tail⟩ := proceed ok
  obtain ⟨go,c⟩ := increment c lt ran
  rw [go] at tail
  exact ⟨Nat.lt_of_not_ge small,less,n,r.heap,r.state,by omega,c,tail⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleIteration
