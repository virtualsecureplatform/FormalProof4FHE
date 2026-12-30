module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcNodeControl

@[expose] public section
/-!
# Recover the node index register writes and replay SHAKE updates
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcNodeReplay

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End Step Place Operand)
open HayateRustUllbcHeap (Heap Datum Address Root)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcDriver (Handler Receipt Next block invoke answer call run)
open HayateRustUllbcCall (Service Request Reply prepare)
open HayateRustUllbcExit (Dispose leave checked)
open HayateRustUllbcHashState (Bytes Output encode digest owner update Read)
open HayateRustUllbcHashCall (executed)
open HayateRustUllbcGuardTail (SafeDrop)
open HayateRustUllbcLocalLibrary (Local library local_call replay)
open HayateRustUllbcTableServices (helpers)
open HayateRustUllbcWorkerInputs (producing)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcStack (handler Imports)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcStore (write replace store load_store root_eq)
open HayateRustUllbcGroupFields (edit)
open HayateRustUllbcRvalue (step)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcResultCall (assigned)
open HayateRustUllbcRelocate (value address push map_eq)
open HayateRustUllbcMirror (enter Mirror mirror)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcCallSites (primary)
open HayateRustUllbcFixedServices (Codec)
open HayateRustUllbcFixedCalls (raw site)
open HayateRustUllbcDigestAdapters (view equal field)
open HayateRustUllbcHashState (history_iff message_iff update_iff reset_iff effect_iff)
open TranscriptFrame (littleEndian)
open HayateRustUllbcNodeServices (method libraryAt decl response request calls answering)
open HayateRustUllbcNodeSteps (next dst moves Ran called shape)
open HayateRustUllbcFixedResponses (local_write)
open HayateRustUllbcFixedFrame (rootAt ptr)
open HayateRustUllbcHashState (message)
open HayateRustUllbcNodeFields (Args Pair Started Encoded Updated assigned afterMoves Recorded)
open HayateRustUllbcNodeHeader (Checked headerBlocks toBlock assembled address₆)
open HayateRustUllbcNodeFields (created converted)
open HayateRustUllbcDigestAdapters (as_ref moved_bytes)
open HayateRustUllbcNodeAbsorb (pair_after absorb)
open HayateRustUllbcNodeChildren (Borrowed left_view left_update right_view right_update)
open HayateRustUllbcNodeResult (reset drop_hash result)
open HayateRustUllbcNodeHeader (start progress)
open HayateRustUllbcNodeAbsorb (first)
open HayateRustUllbcNodeFields (entered)
open HayateRustUllbcLength (targets destination)
open HayateRustUllbcPhases (instructions phases Phase)
open HayateRustUllbcTableState (noTrailer)
open HayateRustReturnValues (target)
open HayateRustMir (SiteRef Instruction Poll Register Rhs)
open HayateRustUllbcForwardSites (emit)

open HayateRustUllbcEval (tagOrBits)
open HayateRustUllbcCapture (collect capture captured Segment Write)
open HayateRustUllbcBlock (beforeExit tick)
open HayateRustUllbcBranchReads (Agrees)
open HayateRustUllbcSchedule (clear)
open HayateRustUllbcFixedSites (external)
open HayateRustUllbcNodeExecution (Frame marked Advanced)
open HayateRustUllbcReceipt (atState)
open HayateRustUllbcOperands (Operands)
open HayateRustUllbcEvent (Event)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcWorkerTargets (resolve)
open HayateRustUllbcNodeSites
open HayateRustUllbcNodeControl (instruction checks observed_at)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k d n t u l fuel gas depth : Nat}
    {mem after post out base cur changed : Heap} {r : Next S} {s s' : S}
    {bb : BasicBlock} {inv : Invocation} {req : Request} {ans : Reply}
    {h env : Handler S} {read : Read} {p : Local} {orders : Order S} {cleanup : Dispose}
    {lib : Imports S} {eval : HayateRustUllbcTableServices.Eval}
    {ev : Option Receipt} {vs xs : List Datum} {v y : Datum} {a b : Address}
    {msg data : Bytes} {pc : Option Nat}
variable {codec : Codec} {len : Option Nat}
variable {used : Nat} {reply : Reply} {cap : Nat} {xs₀ : List Datum}
variable {x₀ x₁ : Output} {lv : Fin 256} {ix : Fin (2^32)}
variable {q : Args} {init : Heap}
variable {ph : Phase} {ref job : SiteRef} {op : Instruction} {how : Poll} {fn : String}
    {rhs : Rhs} {svc svc₀ : Service} {seg : Segment} {writes : List Write}
    {reg tags : Register} {e : End}
theorem live (seen : watch j (k+1) = some (d,n)) :
    (j = 4 ∧ k = 11 ∧ d = 16 ∧ n = 0) ∨
    (j = 4 ∧ k = 12 ∧ d = 17 ∧ n = 1) ∨
    (j = 7 ∧ k = 3 ∧ d = 19 ∧ n = 1) ∨
    (j = 7 ∧ k = 4 ∧ d = 20 ∧ n = 1) ∨
    (j = 8 ∧ k = 3 ∧ d = 22 ∧ n = 2) ∨
    (j = 8 ∧ k = 4 ∧ d = 23 ∧ n = 1) ∨
    (j = 9 ∧ k = 3 ∧ d = 25 ∧ n = 3) ∨
    (j = 9 ∧ k = 4 ∧ d = 26 ∧ n = 1) := by
  unfold watch at seen
  split at seen <;> cases seen <;> simp_all

def active (j : Nat) := j = 0 ∨ j = 10 ∨ j = 12 ∨ j = 14 ∨ j = 15

theorem outside (loc : active j) :
    implementation method j (.direct (decl j)) = none ∧
    resolve (.direct (decl j)) = none ∧
    ∃ ref, primary (siteHooks method j) = some ref := by
  rcases loc with rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl,_,rfl⟩

theorem update_reply (loc : j = 10 ∨ j = 12 ∨ j = 14) (read₀ : Read) :
    atState (handler (libraryAt codec eval p orders read env) cleanup fuel depth)
      method j s mem (request j [ptr 5,.pointer b (some n)]) =
      HayateRustUllbcHashState.eval read₀ mem .shake .update [ptr 5,.pointer b (some n)] := by
  have eq : atState (handler (libraryAt codec eval p orders read env) cleanup fuel depth)
      method j s mem (request j [ptr 5,.pointer b (some n)]) =
      ((HayateRustUllbcHashState.eval read₀ mem .shake .update
        [ptr 5,.pointer b (some n)]).map
        (fun ans => (ans,s))).map Prod.fst := by
    rcases loc with rfl|rfl|rfl <;> rfl
  rw [eq]
  cases HayateRustUllbcHashState.eval read₀ mem .shake .update [ptr 5,.pointer b (some n)] <;> rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcNodeReplay
