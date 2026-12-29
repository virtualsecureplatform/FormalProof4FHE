module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerLibrary

@[expose] public section
/-!
# Recover every worker frame and its reply from an accepting continuation
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerReturn

open HayateRustSource (sourceBody siteHooks count resultImplementation workerImplementation
  workerRange workerResult workerProducer Producer releaseLayout)
open HayateRustUllbc (BasicBlock Invocation Target Operand)
open HayateRustUllbcCall (Request Reply Service Function prepare)
open HayateRustUllbcHeap (Datum Heap Address Root)
open HayateRustUllbcStore (replace)
open HayateRustUllbcStack (Child Imports Frame handler children)
open HayateRustUllbcExit (Dispose success)
open HayateRustUllbcLocalLibrary (Local library observer)
open HayateRustUllbcWorkerTargets (resolve)
open HayateRustUllbcCallSites (primary)
open HayateRustUllbcTargets (implementation)
open HayateRustMir (SiteRef)
open HayateRustUllbcWorkerInputs
open HayateRustUllbcWorkerAdapters (active converted)
open HayateRustUllbcWorkerSites (verified)
open HayateRustUllbcStack (child_iff)
open HayateRustUllbcStackReturn (good_iff)
open HayateRustUllbcReplay (Good)
open HayateRustUllbcParallel (Order select run accepted Each)
open HayateRustUllbcDriver (Handler Receipt invoke answer)
open HayateRustUllbcInput (call)
open HayateRustUllbcWorkerLink (callback at_site)
open HayateRustUllbc (End)
open HayateRustUllbcCall (prepared)
open HayateRustUllbcStore (write)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcWorkerLibrary (dispatch external handled scheduled libraryFor report)
open HayateRustUllbcGuardCheck (poll)
open HayateRustUllbcGuardTail (later)
open HayateRustUllbcGuardRun (accepts_iff)
open HayateRustUllbcGuardBlocks (first)
open HayateRustUllbcProjection (callee)
open HayateRustMir (Poll Instruction)
open HayateRustUllbcResultCall (assigned)
open HayateRustUllbcWorkerPosition (from_callee)
open HayateRustReturnValues (target)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k d u n c fuel depth : Nat} {bb : BasicBlock} {inv : Invocation}
    {mem after out : Heap} {s t : S} {req : Request} {ans : Reply}
    {lib : Imports S} {cleanup : Dispose} {child : Child S} {ref job : SiteRef}
    {enumerated : Bool} {p : Local} {op : Producer}
variable {xs : List Datum}
variable {a : Plan} {f : Function} {l : Nat}
variable {q : S} {order : List Nat} {v : Datum}
variable {env : Handler S} {orders : Order S} {ev : Option Receipt}
    {α : Type} {visible : Nat → Nat → List α → Service} {seen : List α}
variable {how : Poll} {r : Nat}
theorem parallel (pos : first i bb inv = some (.invoke ref d how (some job))) :
    siteHooks i bb.number = .worker ref job ∧ how = .result := by
  have label := from_callee pos
  refine ⟨label,?_⟩
  unfold first callee at pos
  rw [label] at pos
  split at pos <;> cases pos
  rfl
/-- A batch that returns into an accepting continuation. Its result
    has no writes. All callbacks execute on the reconstructed heap. -/
structure Completed (p : Local) (orders : Order S) (env : Handler S)
    (cleanup : Dispose) (fuel depth i b k : Nat) (s : S) (after : Heap)
    (req : Request) (inv : Invocation) (out : Heap) (t : S) (ev : Option Receipt)
    (a : Plan) : Prop where
  outside : implementation i b req.func = none
  selected : ∃ c mode, resolve req.func = some (k,c,mode) ∧ plan after req c mode = some a
  frames : Each (libraryFor p orders env) cleanup fuel depth k after a
    (select a (orders i b s after req)) s t
  record : ev = some ⟨after,req,accepted⟩
  assigned : write after inv.dest accepted.value = some out

theorem Completed.matches (batch : Completed p orders env cleanup fuel depth i j k s
    after req inv out t ev a) :
    HayateRustUllbcDriver.Matches (report visible i j seen) ev := by
  obtain ⟨_,_,fn,_⟩ := batch.selected
  rw [batch.record]
  rintro _ eq
  cases eq
  exact HayateRustUllbcWorkerLibrary.callback_reply batch.outside fn
theorem performed (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u)
    (pos : first i bb inv = some (.invoke ref d how (some job)))
    (args : prepare mem inv = some (req,after))
    (ran : invoke (handler (libraryFor p orders env) cleanup fuel depth)
      i bb.number s mem inv = some (out,t,ev))
    (next : later i (some j) out) :
    ∃ k a, target i job = .body k ∧
      Completed p orders env cleanup fuel depth i bb.number k s after req inv out t ev a := by
  obtain ⟨label,rfl⟩ := parallel pos
  obtain ⟨outside,k,c,mode,fn,_,jobFn,_⟩ := callback top hit label term args
  obtain ⟨ans,changed,sent,receipt,updates,wrote⟩ :=
    handled args (external top hit term label args) ran
  obtain ⟨dst,guard⟩ := poll top hit term pos
  rw [later,guard,accepts_iff,assigned dst wrote] at next
  rw [dispatch top hit term label args fn] at sent
  obtain ⟨a,ok,done⟩ := Option.bind_eq_some_iff.mp sent
  obtain ⟨rfl,frames⟩ := HayateRustUllbcParallel.all_frames done next
  cases updates
  exact ⟨k,a,jobFn,outside,⟨c,mode,fn,ok⟩,frames,receipt,wrote⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerReturn
