module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGroupExecution

@[expose] public section
/-!
# Recover the same receiver and relocated RoundTables for every parallel worker
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcTableWorkers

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
theorem input (loaded : l.Loaded base) : Input base l.params l.ng := by
  refine ⟨l.table,l.groups,rfl,?_⟩
  unfold Layout.Loaded at loaded
  rw [Address.load,loaded]
  rfl

theorem installed (ctx : Bound base l.params host) :
    install host l.table l.queries l.nq l.depth l.width = host := by
  obtain ⟨a,b,n,fst,snd,slot⟩ := ctx.closure
  change some (Datum.pointer l.table none) = some (.pointer a none) at fst
  change some (Datum.pointer l.queries (some l.nq)) = some (.pointer b (some n)) at snd
  cases fst
  cases snd
  have x : host (.localSlot 3) = .bits l.depth :=
    ctx.same.arguments (k := 2) (v := .bits l.depth) rfl rfl
  have y : host (.localSlot 4) = .bits l.width :=
    ctx.same.arguments (k := 3) (v := .bits l.width) rfl rfl
  rw [install,overwrite slot,overwrite x,overwrite y]
theorem passed (ctx : Bound base l.params host)
    (frame : Frame lib cleanup fuel depth tableCallback.id s host (args k) post accepted t) :
    ∃ after d last, depth = d+1 ∧ Mirror host after ∧
      Frame lib cleanup fuel d worker s after (l.shift.shift.args k) last accepted t := by
  obtain ⟨after,req,d,last,_,lower,body,sent,ran⟩ := HayateRustUllbcCallbackChild.child frame
  obtain ⟨same,kept⟩ := visible (installed ctx) body sent
  rw [same] at ran
  exact ⟨after,d,last,lower,kept,ran⟩

theorem receivers
    (ran : Each (library (helpers eval p) orders read env) cleanup fuel depth
      tableCallback.id mem plan jobs s t) :
    t = s ∧ ∀ k ∈ jobs, ∃ d post, depth = d+1 ∧
      Frame (library (helpers eval p) orders read env) cleanup fuel d tableCallback.id s
        (plan.heap mem) (plan.values k) post accepted s := by
  induction ran with
  | nil => exact ⟨rfl,fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons lower head _ ih =>
    have eq := HayateRustUllbcDigestReceiver.receiver (by decide +kernel) head
    cases eq
    refine ⟨ih.1,?_⟩
    intro k pos
    rcases List.mem_cons.mp pos with rfl|rest
    · exact ⟨_,_,lower,head⟩
    exact ih.2 k rest
theorem schedule (loaded : l.Loaded base)
    (ran : run (handlerFor eval p orders read env cleanup fuel depth) cleanup tablePaths.id
      gas (some 0) (enter tablePaths.id base l.params) s = some (post,t))
    (good : Good tablePaths.id none post) :
    t = s ∧ ∃ host, ∃ jobs : List Nat, Bound base l.params host ∧ jobs.Perm (List.range l.ng) ∧
      ∀ k ∈ jobs, ∃ d after last, depth = d+2 ∧ Mirror host after ∧
        Frame (library (helpers eval p) orders read env) cleanup fuel d worker s
          after (l.shift.shift.args k) last accepted s := by
  have arity : l.params.length = (sourceBody tablePaths.id).arity := rfl
  obtain ⟨_,_,slot,same,tail⟩ := prologue arity (input loaded) ran
  obtain ⟨req,after,plan,_,_,_,body,moved,range,called⟩ := prepared_batch slot tail good
  obtain ⟨_,_,sel,known⟩ := called.selected
  obtain ⟨pos,ctx⟩ := actual arity (input loaded) same body moved sel known
  let jobs := HayateRustUllbcParallel.select plan (orders tablePaths.id 4 s after req)
  have perm : jobs.Perm (List.range l.ng) := by
    have h := HayateRustUllbcParallel.complete plan (orders tablePaths.id 4 s after req)
    rwa [range,HayateRustUllbcWorkerInputs.Source.length,Nat.sub_zero] at h
  obtain ⟨eq,all⟩ := receivers (read := read) (eval := eval) called.frames
  refine ⟨eq,_,jobs,ctx,perm,?_⟩
  intro k member
  obtain ⟨d,post,lower,frame⟩ := all k member
  rw [arguments pos range k] at frame
  obtain ⟨after,d',last,lw,im,worker₀⟩ := passed ctx frame
  exact ⟨d',after,last,by omega,im,worker₀⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcTableWorkers
