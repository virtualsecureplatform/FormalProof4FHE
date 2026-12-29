module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGroupSlice

@[expose] public section
/-!
# Derive the 64-bit range bound from the actual group assertions in every accepted batch
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGroupBound

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation Place Step Operand)
open HayateRustUllbcHeap (Datum Heap Address Root read)
open HayateRustUllbcStore (replace write)
open HayateRustUllbcRelocate (push value address)
open HayateRustUllbcMirror (mirror enter argument)
open HayateRustUllbcConditions (source source_mem)
open HayateRustUllbcDriver (Handler Receipt Next block invoke run call)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcCall (Request Reply prepare)
open HayateRustUllbcRvalue (step assign borrow)
open HayateRustUllbcMove (take)
open HayateRustUllbcStack (handler Frame Imports)
open HayateRustUllbcParallel (accepted)
open HayateRustUllbcTableBorrows (captures)
open HayateRustUllbcTableEnvironment (Bound args)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcPrivateImage (Words)
open HayateRustCalls (Call)
open HayateRustUllbcCallbackFrame
open HayateRustUllbcStackReturn (Returned at_site result)
open HayateRustUllbcExit (leave)
open HayateRustUllbcCallSites (primary)
open HayateRustReturnValues (target)
open HayateRustUllbcMirror (Mirror)
open HayateRustUllbcCallbackOperands (verify term prepared visible moved values)
open HayateRustUllbcWriteback (reply_iff paths Updates)
open HayateRustUllbcStore (root_eq)
open HayateRustUllbcCallbackChild (forwarded forwarded_call)
open HayateRustUllbcTableInput (Input)
open HayateRustUllbcTableFrames (callbacks)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcReplay (Good)
open HayateRustUllbcTableGroups (doubly_relocated)
open HayateRustUllbcRvalue (evaluate)
open HayateRustUllbcBranchReads (read_slot)
open HayateRustUllbcExit (asserted)
open HayateRustUllbcGroupSlice (less)
open HayateRustUllbcWorkerInputs (Plan)
open HayateRustUllbcParallel (Each select complete)
open HayateRustUllbcTableJobs (at_index)
open HayateRustUllbcTableEnvironment (arguments)
open HayateRustUllbcCallbackBank (packed delivered)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {i j k n len x y u gas d fuel depth : Nat} {a b : Address}
    {mem host after post out init : Heap} {c : Call α} {xs : List Datum}
    {s t : S} {r : Next S} {ans : Reply} {lib : Imports S} {cleanup : Dispose}
    {req : Request} {inv : Invocation} {ev : Option Receipt}
variable {cur : Heap}
variable {h : Handler S} {changed last : Heap}
variable {p : Local} {env : Handler S} {orders : Order S}
variable {groups : Address}
variable {plan : Plan} {order : List Nat} {free : Call α}
theorem compared (bound : Bound mem xs host)
    (arity : xs.length = (sourceBody tablePaths.id).arity)
    (word : Words tablePaths.id c xs) (size : Input mem xs n)
    (frame : Frame lib cleanup fuel depth tableCallback.id s host (args k) post accepted t) :
    k % 2^64 < n % 2^64 := by
  obtain ⟨after,d,last,_,next,inner⟩ := forwarded_call bound arity word frame
  obtain ⟨a,b,len,x,y,rfl,_⟩ := fixed bound arity word
  obtain ⟨ptr,groups,first,field⟩ := size
  change some (Datum.pointer a none) = some (.pointer ptr none) at first
  cases first
  exact less (b := b) (len := len) (x := x) (y := y) bound.same.outer next field inner
/-- A too-long range contains its own reduced length. The strict
    comparison at that index would compare a word with itself. -/
theorem length_lt (all : ∀ k, k < n → k % 2^64 < n % 2^64) : n < 2^64 := by
  apply Decidable.byContradiction
  intro large
  have small := Nat.mod_lt n (show 0 < 2^64 by decide +kernel)
  have lt := all _ (Nat.lt_of_lt_of_le small (Nat.le_of_not_lt large))
  rw [Nat.mod_eq_of_lt small] at lt
  exact Nat.lt_irrefl _ lt

theorem bounded (bound : Bound mem xs (plan.heap after))
    (arity : xs.length = (sourceBody tablePaths.id).arity)
    (word : Words tablePaths.id c xs) (size : Input mem xs n)
    (slot : plan.slot = 9) (range : plan.items = .range 0 n)
    (ran : Each lib cleanup fuel depth tableCallback.id after plan (select plan order) s t) :
    n < 2^64 := by
  apply length_lt
  intro k lt
  have perm : (select plan order).Perm (List.range n) := by
    have eq := complete plan order
    rwa [range,HayateRustUllbcWorkerInputs.Source.length,Nat.sub_zero] at eq
  obtain ⟨d,u,v,post,_,frame⟩ := at_index ran (perm.mem_iff.mpr (List.mem_range.mpr lt))
  rw [arguments slot range k] at frame
  exact compared bound arity word size frame

theorem accepted_length (arity : xs.length = (sourceBody tablePaths.id).arity)
    (word : Words tablePaths.id c xs) (size : Input mem xs n)
    (done : run (handler (libraryFor p orders env) cleanup fuel depth)
      cleanup tablePaths.id gas (some 0) (enter tablePaths.id mem xs) s = some (out,t))
    (good : Good tablePaths.id none out) : n < 2^64 := by
  obtain ⟨_,bound,_,_,all⟩ := callbacks arity size done good
  apply length_lt
  intro k lt
  obtain ⟨_,_,_,_,_,_,frame⟩ := all k lt
  exact compared bound arity word size frame
theorem words (bound : Bound mem xs host)
    (arity : xs.length = (sourceBody tablePaths.id).arity)
    (word : Words tablePaths.id c xs) (small : k < 2^64) :
    Words tableWorker.id (packed c k free) (forwarded xs k) := by
  obtain ⟨a,b,len,x,y,rfl,xsml,ysml,xval,yval,_⟩ := fixed bound arity word
  intro i range isWord
  change i < 5 at range
  have cases₀ : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases cases₀ with rfl|rfl|rfl|rfl|rfl
  · contradiction
  · contradiction
  · exact ⟨x,xsml,rfl,xval⟩
  · exact ⟨y,ysml,rfl,yval⟩
  exact ⟨k,small,rfl,rfl⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGroupBound
