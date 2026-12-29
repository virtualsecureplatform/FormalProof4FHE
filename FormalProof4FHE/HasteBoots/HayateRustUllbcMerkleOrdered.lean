module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleIteration

@[expose] public section
/-!
# Prove that a successful Merkle run checks the entire slice in strictly increasing order
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleOrdered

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
open HayateRustUllbcMerkleIteration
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
structure Checked (l : Layout) (k : Nat) : Prop where
  limited : ∀ i (hi : i < l.ids.length), i < k → l.ids[i] < 2^l.height
  increasing : ∀ i j (hi : i < l.ids.length) (hj : j < l.ids.length),
    i < j → j < k → l.ids[i] < l.ids[j]

theorem start_check (l : Layout) : Checked l 0 :=
  ⟨fun _ _ no => (Nat.not_lt_zero _ no).elim,fun _ _ _ _ _ no => (Nat.not_lt_zero _ no).elim⟩

theorem Checked.extend (ok : Checked l k) (lt : k < l.ids.length) (small : l.ids[k] < 2^l.height)
    (inc : k > 0 → l.ids[k-1]'(by omega) < l.ids[k]) : Checked l (k+1) := by
  constructor
  · intro i hi h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with inside|rfl
    · exact ok.limited i hi inside
    exact small
  intro i j hi hj smaller h
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with inside|eq
  · exact ok.increasing i j hi hj smaller inside
  subst j
  have up := inc (by omega)
  by_cases eq : i = k-1
  · subst i
    exact up
  exact Nat.lt_trans (ok.increasing i (k-1) hi (by omega) (by omega) (by omega)) up

theorem Checked.all (ok : Checked l l.ids.length) :
    l.ids.Pairwise (· < ·) ∧ ∀ x ∈ l.ids, x < 2^l.height := by
  refine ⟨List.pairwise_iff_getElem.mpr (fun i j hi hj lt => ok.increasing i j hi hj lt hj),?_⟩
  intro x mem
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
  exact ok.limited i hi hi
/-- The induction decreases the evaluator's fuel, keeping the actual
    post-loop run and its heap available for the rest of check_multi. -/
theorem scanned (c : Cursor base l k mem) (checked : Checked l k)
    (ok : Accept h cleanup gas (some 14) mem s) :
    Checked l l.ids.length ∧ ∃ n after t, Cursor base l l.ids.length after ∧
      Accept h cleanup n (some 30) after t := by
  induction gas using Nat.strongRecOn generalizing k mem s with
  | ind gas ih =>
    obtain ⟨_,r,h₁,ran,tail⟩ := proceed ok
    obtain ⟨go,c,x,y⟩ := measure c ran
    rw [go] at tail
    obtain ⟨_,r,h₂,ran,tail⟩ := proceed tail
    obtain ⟨go,c⟩ := continues c x y ran
    rw [go] at tail
    split at tail
    · rename_i lt
      obtain ⟨small,inc,n,_,_,h₃,c,tail⟩ := iteration c lt tail
      exact ih n (by omega) c (checked.extend lt small inc) tail
    obtain ⟨_,r,_,ran,tail⟩ := proceed tail
    obtain ⟨go,c⟩ := jump18 c ran
    rw [go] at tail
    obtain ⟨eq,done⟩ := exit_check c tail
    subst k
    exact ⟨checked,done⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleOrdered
