module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcTableWorkers

@[expose] public section
/-!
# Lift the worker's paired child executions to every scheduled table group
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcTableVerified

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
open HayateRustUllbcVectorSites (raw)
open HayateRustUllbcCallSites (primary)
open HayateRustReturnValues (target)
open HayateRustUllbcGroupSlice (firstBlock flag flag_lt)
open HayateRustUllbcRelocate (value push address map_eq)
open HayateRustUllbcMirror (enter mirror Mirror)
open HayateRustUllbcLeafSlots (result vector each)
open HayateRustUllbcBranchReads (read_slot)
open HayateRustUllbcExit (asserted)
open HayateRustUllbcRvalue (borrow)
open HayateRustUllbcCallbackChild (forwarded)
open HayateRustUllbcCallbackFrame (twice)
open HayateRustUllbcGroupLayout
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcGroupFields
open HayateRustUllbcTableBorrows (reborrow)
open HayateRustUllbcGroupFirst (measured)
open HayateRustUllbcGroupSelect
open HayateRustUllbcGroupMembers (borrowed withMembers)
open HayateRustUllbcGroupMembers (asking)
open HayateRustUllbcGroupLeafArgs
open HayateRustUllbcExit (success)
open HayateRustUllbcLeafSlots (handlerFor)
open HayateRustUllbcGroupHashed
open HayateRustUllbcGroupUnwrap (continued branched switched extracted)
open HayateRustUllbcGroupLayout.Layout (digests)
open HayateRustUllbcGroupDigests (sliced sliced_image collected)
open HayateRustUllbcGroupPathBound (validated image checked)
open HayateRustUllbcGroupPathArgs
open HayateRustUllbcPathResult (unchanged)
open HayateRustUllbcExit (drop)
open HayateRustUllbcGroupVote (checked_path accepted_path dropping stopped)
open HayateRustUllbcGroupPathBound (in_range)
open HayateRustUllbcGuardRun (continuation)
open HayateRustUllbcWorkerInputs (producing)
open HayateRustUllbcWorkerLibrary (scheduled)
open HayateRustUllbcLocalLibrary (restrict)
open HayateRustUllbcGroupRoute
open HayateRustUllbcParallel (accepted)
open HayateRustUllbcGroupExecution (accepted_worker)
open HayateRustUllbcTableEnvironment (Bound args arguments actual)
open HayateRustUllbcCallbackFrame (install)
open HayateRustUllbcCallbackOperands (visible)
open HayateRustUllbcTableFrames (prologue)
open HayateRustUllbcTableExecution (prepared_batch)
open HayateRustUllbcParallel (Each)
open HayateRustUllbcWorkerInputs (Plan)
open HayateRustUllbcTableInput (Input)
open HayateRustUllbcTableWorkers (input schedule)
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
variable {base prior : Heap} {index : Nat}
variable {l : Layout} {changes : List (Nat × Datum)}
    {ty src dst dest arg f q field inner : Nat} {mode : Bool}
variable {members : List Datum} {ans : Reply} {final changed : Heap}
variable {w : Witness}
variable {host : Heap} {plan : Plan} {jobs : List Nat}
def Group (eval : Eval) (p : Local) (orders : Order S) (read : Read) (env : Handler S)
    (cleanup : Dispose) (fuel depth : Nat) (s : S) (host : Heap) (l : Layout) (k : Nat) :=
  ∃ d after last ms ds, let w := Witness.mk after l.shift.shift k ms ds
    depth = d+2 ∧ Mirror host after ∧ w.Fits read ∧
    Frame (library (helpers eval p) orders read env) cleanup fuel d worker s
      after (l.shift.shift.args k) last accepted s ∧
    Frames (library (helpers eval p) orders read env) cleanup fuel d s w ∧
    Follows (handlerFor eval p orders read env cleanup fuel d) cleanup w
      (some 0) (enter worker after (l.shift.shift.args k)) s

theorem bounded (all : ∀ k, k < l.ng →
    k % 2^64 < l.ng % 2^64 ∧ k % 2^64 < l.np % 2^64) :
    l.ng < 2^64 ∧ l.ng ≤ l.np % 2^64 ∧ l.ng ≤ l.np := by
  have small := HayateRustUllbcGroupBound.length_lt (fun k h => (all k h).1)
  have le : l.ng ≤ l.np % 2^64 := by
    apply Nat.le_of_not_gt
    intro lt
    have bound := (all _ lt).2
    rw [Nat.mod_eq_of_lt (Nat.lt_trans lt small)] at bound
    exact Nat.lt_irrefl _ bound
  exact ⟨small,le,Nat.le_trans le (Nat.mod_le _ _)⟩

/-- In the actual validated order, every group has both a leaf computation
    and a true Merkle check. The empty range imposes no callback depth requirement. -/
theorem batch (safe : SafeDrop cleanup) (quiet : Quiet eval) (loaded : l.Loaded base)
    (ran : run (handlerFor eval p orders read env cleanup fuel depth) cleanup tablePaths.id
      gas (some 0) (enter tablePaths.id base l.params) s = some (post,t))
    (good : Good tablePaths.id none post) :
    t = s ∧ l.ng < 2^64 ∧ l.ng ≤ l.np % 2^64 ∧ l.ng ≤ l.np ∧
      ∃ host, ∃ jobs : List Nat, Bound base l.params host ∧ jobs.Perm (List.range l.ng) ∧
        ∀ k, k < l.ng → k ∈ jobs ∧
          Group eval p orders read env cleanup fuel depth s host l k := by
  obtain ⟨eq,host,jobs,ctx,perm,all⟩ := schedule loaded ran good
  have full (k : Nat) (lt : k < l.ng) : k ∈ jobs ∧
      Group eval p orders read env cleanup fuel depth s host l k := by
    have member := perm.mem_iff.mpr (List.mem_range.mpr lt)
    obtain ⟨d,after,last,lower,im,frame⟩ := all k member
    have loaded' := l.shift.relocated im (l.relocated ctx.same.outer loaded)
    obtain ⟨_,ms,ds,fits,frames,path⟩ := accepted_worker safe quiet loaded' frame
    exact ⟨member,d,after,last,ms,ds,lower,im,fits,frame,frames,path⟩
  have bounds := bounded (l := l) (by
    intro k lt
    obtain ⟨_,_,_,_,_,_,_,_,fit,_⟩ := full k lt
    exact ⟨fit.2.2.2.1,fit.2.2.2.2.1⟩)
  exact ⟨eq,bounds.1,bounds.2.1,bounds.2.2,host,jobs,ctx,perm,full⟩
theorem Group.depth_bound (ok : Group eval p orders read env cleanup fuel depth s host l k) :
    3 ≤ depth := by
  obtain ⟨_,_,_,_,_,lower,_,_,_,frames,_⟩ := ok
  obtain ⟨_,_,_,level,_⟩ := frames.path
  omega

theorem Group.leaves (ok : Group eval p orders read env cleanup fuel depth s host l k)
    (small : l.nq < 2^64) :
    ∃ d after ms, ∃ ds : List Output, depth = d+2 ∧ Mirror host after ∧
      (l.shift.shift.members k).load after = some (.vector ms) ∧
      ds.length = l.nq ∧ each read ds ∧
      Frames (library (helpers eval p) orders read env) cleanup fuel d s
        ⟨after,l.shift.shift,k,ms,ds⟩ := by
  obtain ⟨d,after,_,ms,ds,lower,im,fit,_,frames,_⟩ := ok
  exact ⟨d,after,ms,ds,lower,im,fit.2.1,Eq.trans fit.2.2.2.2.2.1
    (Nat.mod_eq_of_lt small),fit.2.2.2.2.2.2,frames⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcTableVerified
