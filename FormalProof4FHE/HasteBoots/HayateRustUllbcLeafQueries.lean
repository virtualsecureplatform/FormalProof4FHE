module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLeafLength

@[expose] public section
/-!
# Recover the query pointer and exact vector size from any successful table_hashes frame
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcLeafQueries

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End Step Operand Place)
open HayateRustUllbcHeap (Datum Heap Root Address)
open HayateRustUllbcRvalue (step assign evaluate)
open HayateRustUllbcSlotEffects (intact arguments moved body exit)
open HayateRustUllbcReadOnlyCalls (Quiet keeps)
open HayateRustUllbcGuards (separate avoids follow need)
open HayateRustUllbcSeparate (writing taking)
open HayateRustUllbcLength (targets destination)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcGuardTail (SafeDrop dropped later)
open HayateRustUllbcHashState (Output digest Read service Bytes)
open HayateRustUllbcCall (Reply Request prepare prepared)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcDriver (Handler Receipt call invoke block run Next)
open HayateRustUllbcStack (Frame Imports Child handler children)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcTableServices (Eval helpers)
open HayateRustUllbcReplay (Good completed)
open HayateRustUllbcResultCall (assigned)
open HayateRustUllbcStackReturn (at_site Returned)
open HayateRustUllbcGuardMoves (original transferred)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcMove (take takeAll)
open HayateRustUllbcDigestReturns (Produced library)
open HayateRustUllbcStore (replace root_eq write)
open HayateRustUllbcLeafSlots
open HayateRustUllbcVectorSites (raw)
open HayateRustUllbcCallSites (primary)
open HayateRustReturnValues (target)
open HayateRustUllbcLeafBorrow (empty appended computed finished reserved)
open HayateRustUllbcGuardRun (continuation)
open HayateRustUllbcRelocate (value push pop map_eq back)
open HayateRustUllbcDigestReturns (relocated)
open HayateRustUllbcWriteback (reply reply_iff)
open HayateRustUllbcLocalLibrary (restrict)
open HayateRustUllbcWorkerInputs (producing)
open HayateRustUllbcWorkerLibrary (scheduled)
open HayateRustUllbcGroupSlice (flag flag_lt)
open HayateRustUllbcBranchReads (read_slot)
open HayateRustUllbcLeafBorrow (entered pushCall)
open HayateRustUllbcLeafCount
open HayateRustUllbcHeap (operand)
open HayateRustUllbcRvalue (binary)
open HayateRustUllbcLeafCounter (measured tested incremented)
open HayateRustUllbcMirror (enter)
open HayateRustUllbcRelocate (address)
open HayateRustUllbcLeafLength (returned)
open HayateRustUllbcRvalue (borrow)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k n d u fuel depth gas : Nat} {bb : BasicBlock} {inv : Invocation}
    {s t : S} {mem post after out : Heap} {r : Next S} {pc : Option Nat}
    {a : Reply} {ev : Option Receipt} {xs : List Datum}
    {lib : Imports S} {cleanup : Dispose} {h env : Handler S} {p : Local}
    {orders : Order S} {child : Child S} {read : Read} {e : End} {v : Datum} {z : Output}
variable {eval : Eval} {req : Request} {cur : Heap}
variable {ds : List Output} {msg : Bytes}
variable {addr : Address} {cap len : Nat}
def entry := tableLeaves.ullbc.blocks[0]'(by decide +kernel)
def borrowQueries : Step := .assign (.slot 14 60089)
  (.ref .shared (.deref (.slot 5 43439) 30708) (.copy (.metadata (.slot 5 43439) 827)))

theorem slice_needed {src dst ty dest inner word : Nat}
    (ran : step mem (.assign (.slot dst dest) (.ref .shared (.deref (.slot src ty) inner)
      (.copy (.metadata (.slot src ty) word)))) = some out) :
    ∃ a n, mem (.localSlot src) = .pointer a (some n) := by
  obtain ⟨⟨_,_⟩,rhs,_⟩ := Option.bind_eq_some_iff.mp ran
  rw [evaluate,HayateRustUllbcRvalue.borrow] at rhs
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp rhs
  obtain ⟨_,md,_⟩ := Option.bind_eq_some_iff.mp more
  have present := HayateRustUllbcMove.original md
  change Address.load mem (.metadata (.root (.localSlot src))) = _ at present
  rw [Address.load,Address.load] at present
  cases val : mem (.localSlot src) <;> rw [val] at present <;> try contradiction
  rename_i addr size
  cases size
  · contradiction
  exact ⟨_,_,rfl⟩

theorem query_argument (ran : block h cleanup method entry mem s = some r) :
    ∃ addr n, mem (.localSlot 5) = .pointer addr (some n) := by
  obtain ⟨cur,_,ran,_⟩ := completed ran
  let front := entry.body.take 22
  have split : entry.body = front ++ [borrowQueries] := rfl
  rw [split,List.foldlM_append] at ran
  obtain ⟨mid,done,tail⟩ := Option.bind_eq_some_iff.mp ran
  rw [← body (d := 5) (steps := front) (by decide +kernel) done]
  obtain ⟨_,took,_⟩ := Option.bind_eq_some_iff.mp tail
  exact slice_needed (src := 5) took
theorem queries (frame : Frame lib cleanup fuel depth method s mem xs post a t) :
    ∃ addr n, xs[4]? = some (.pointer addr (some n)) := by
  have run := frame.executed
  cases fuel with
  | zero => contradiction
  | succ gas =>
    obtain ⟨bb,r,hit,done,_⟩ := HayateRustUllbcDriver.split run
    have first : source method 0 = some entry := rfl
    cases first.symm.trans hit
    obtain ⟨b,n,src⟩ := query_argument done
    change value push (xs[4]?.getD .vacant) = .pointer b (some n) at src
    cases arg : xs[4]? <;> rw [arg] at src <;> try contradiction
    rename_i v
    cases v <;> try contradiction
    rename_i addr len
    cases len
    · cases src
    exact ⟨_,_,rfl⟩

theorem from_run (safe : SafeDrop cleanup) (quiet : Quiet eval)
    (frame : Frame (library (helpers eval p) orders read env) cleanup fuel depth method
      s mem xs post a t)
    (ok : HayateRustUllbcExit.success a.value = true) :
    ∃ addr n ds, xs[4]? = some (.pointer addr (some n)) ∧
      post (.localSlot 0) = result ds ∧ a = ⟨result ds,[]⟩ ∧
      ds.length = n % 2^64 ∧ each read ds := by
  obtain ⟨addr,n,ptr⟩ := queries frame
  obtain ⟨ds,eq⟩ := returned safe quiet frame ok ptr
  exact ⟨addr,n,ds,ptr,eq⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcLeafQueries
