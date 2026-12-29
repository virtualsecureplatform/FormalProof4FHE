module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleOrdered

@[expose] public section
/-!
# Recover checked Merkle queries from every true frame return
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleQueries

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
open HayateRustUllbcMerkleOrdered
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
structure Validated (l : Layout) : Prop where
  shallow : l.height ≤ 32
  nonempty : l.ids ≠ []
  matched : l.ids.length = l.size
  sorted : l.ids.Pairwise (· < ·)
  range : ∀ x ∈ l.ids, x < 2^l.height

theorem validated (ctx : Context base l mem)
    (ok : Accept (service eval p orders env cleanup fuel depth) cleanup gas (some 0) mem s) :
    Validated l ∧ ∃ n after t, Cursor base l l.ids.length after ∧
      Accept (service eval p orders env cleanup fuel depth) cleanup n (some 30) after t := by
  obtain ⟨nonempty,same,_,_,_,c,init⟩ := started ctx ok
  obtain ⟨check,next⟩ := scanned c (start_check l) init
  obtain ⟨sorted,range⟩ := check.all
  exact ⟨⟨c.shallow,nonempty,same,sorted,range⟩,next⟩

/-- No sorting or well-formedness premise on the list. A true vote
    from the actual Rust frame entails all five query checks. -/
theorem accepted (valid : l.Valid base)
    (frame : Frame (libraryFor (helpers eval (install p)) orders env) cleanup fuel depth
      method s base l.args post ⟨.bits 1,[]⟩ t) :
    Validated l := by
  have ret : (post (.localSlot 0)).present = some (.bits 1) :=
    (HayateRustUllbcWriteback.reply_iff.mp frame.returned).1
  exact (validated (eval := eval) (p := p) (orders := orders) (env := env)
    (cleanup := cleanup) (fuel := fuel) (depth := depth) (gas := fuel) (s := s)
    (initial valid) ⟨post,t,frame.executed,HayateRustUllbcBranchReads.present ret⟩).1
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleQueries
