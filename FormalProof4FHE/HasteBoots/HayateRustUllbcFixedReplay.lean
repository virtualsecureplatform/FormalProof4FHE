module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcFixedBranches

@[expose] public section
/-!
# Recover real requests and replay SHAKE updates without the hash world
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcFixedReplay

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
open HayateRustUllbcFixedServices
open HayateRustUllbcFixedCalls (raw site calls request response answering)
open HayateRustUllbcFixedSteps (next dst Ran shape called moves)
open HayateRustUllbcEffects (Path Change follow destination)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcFixedVisible (Visible Encoded visible live_value)
open HayateRustUllbcEffects (local_unchanged)
open HayateRustUllbcFixedDrops (Owned result_owned vector_owned)
open HayateRustUllbcHashState (history_iff message_iff update_iff reset_iff effect_iff)
open HayateRustUllbcTableBorrows (reborrow)
open HayateRustUllbcFixedFrame (Frame Captured Ready Start Retry Written ptr view zeros rootAt)
open HayateRustUllbcFixedResponses (replied assigned_result plain enabled Recorded marked Advanced afterMoves)
open HayateRustUllbcFixedBorrows (stack_moves vec_moves fast slow cleared)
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
open HayateRustUllbcFixedSites
open HayateRustUllbcFixedControl (instruction observed_at checks)
open HayateRustUllbcLeafTests (matches_slot)
open HayateRustUllbcFixedTags (same_block written_at post_call unwrap_tag)
open HayateRustUllbcReceipt (atState)
open HayateRustUllbcOperands (Operands)
open HayateRustUllbcEvent (Event)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcWorkerTargets (resolve)
open HayateRustUllbcFixedCalls (decl)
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
variable {codec : Codec} {buf : Buffers} {len : Option Nat}
variable {used : Nat} {reply : Reply} {cap : Nat} {xs₀ : List Datum}
variable {changes : List Change} {path : Path} {root : Root} {form : HayateRustUllbc.Field}
variable {n₀ d₀ : Nat} {bytes words : Bytes} {z : Output}
variable {ph : Phase} {ref job : SiteRef} {op : Instruction} {how : Poll} {fn : String}
    {rhs : Rhs} {svc svc₀ : Service} {seg : Segment} {writes : List Write}
    {reg tags : Register} {e : End}
variable {oper : Operands} {rec₀ : Receipt} {read₀ : Read}
/-- An observed visit describes exactly the request which produced
    the receipt, including all moves and the post-move heap. -/
theorem from_receipt (hit : source i bb.number = some bb)
    (ran : block h cleanup i bb mem s = some r)
    (phase : (phases i bb)[k]? = some ph)
    (pos : (instructions i bb)[k]? = some (.visit ref))
    (prior : ((phases i bb).take k).foldlM (tick svc) mem = some cur)
    (ev : Event svc cur post ph (.visit ref) oper after)
    (record : r.receipt = some rec₀) :
    oper = .call rec₀.request ∧ after = rec₀.memory ∧
      atState h i bb.number s after rec₀.request = some rec₀.reply := by
  obtain ⟨head,_,body,called,_⟩ := completed ran
  rw [record] at called
  obtain ⟨inv,j,u,term,took,done⟩ := HayateRustUllbcLocalReceipt.called called
  have first := HayateRustUllbcReport.head (source_mem hit) term phase pos (ref := ref) rfl
  obtain ⟨req,eq,moved⟩ := HayateRustUllbcPrivateEvent.request first ev
  have same := Option.some.inj
    (body.symm.trans (HayateRustUllbcCallPrefix.before_call phase pos first prior))
  rw [same] at took
  obtain ⟨eq₀,eq₁⟩ := Prod.mk.inj (Option.some.inj (moved.symm.trans took))
  exact ⟨by rw [eq,eq₀],eq₁,by rw [atState,eq₁,done]; rfl⟩

theorem outside (sel : Selected i) (loc : j = 0 ∨ j = 12 ∨ j = 19 ∨ j = 21) :
    implementation i j (.direct (decl i j)) = none ∧
    resolve (.direct (decl i j)) = none ∧
    ∃ ref, primary (siteHooks i j) = some ref := by
  rcases loc with rfl|rfl|rfl|rfl <;>
    rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact ⟨rfl,rfl,_,rfl⟩
/- The update operation can be replayed without a hash world.
    Only the reset actually reads the oracle. -/
set_option maxHeartbeats 11000000 in
theorem update_reply (sel : Selected i) (loc : j = 12 ∨ j = 21) (read₀ : Read) :
    atState (handler (libraryAt codec eval p orders read env) cleanup fuel depth)
      i j s mem (request i j [ptr 3,view d n]) =
      HayateRustUllbcHashState.eval read₀ mem .shake .update [ptr 3,view d n] := by
  have eq : atState (handler (libraryAt codec eval p orders read env) cleanup fuel depth)
      i j s mem (request i j [ptr 3,view d n]) =
      ((HayateRustUllbcHashState.eval read₀ mem .shake .update [ptr 3,view d n]).map
        (fun ans => (ans,s))).map Prod.fst := by
    rcases loc with rfl|rfl <;>
      rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [eq]
  cases HayateRustUllbcHashState.eval read₀ mem .shake .update [ptr 3,view d n] <;> rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcFixedReplay
