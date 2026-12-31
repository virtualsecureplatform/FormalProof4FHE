module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBulkProgress

@[expose] public section
/-!
# Recover the five dynamic word inputs from their exact phase positions
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBulkLive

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
open HayateRustUllbcFixedServices (Codec Buffers standard owned range writeBytes lengthResult)
open NativeTranscript (utf8)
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
variable {codec full : Codec} {buf : Buffers} {len : Option Nat} {z : Output}

open HayateRustUllbcFixedCalls (site raw)
open HayateRustUllbcFixedSteps (moves)
open HayateRustUllbcParameterServices (service libraryAt)
open HayateRustUllbcParameterCalls (request response sites decl)
open HayateRustUllbcParameterSteps (Ran replied assigned_result dst next)
open HayateRustUllbcFixedVisible (Visible visible Encoded)
open HayateRustUllbcFixedFrame (Start Ready Captured ptr view zeros rootAt)
open HayateRustUllbcHashState (update_iff reset_iff effect_iff)
open HayateRustUllbcTableBorrows (reborrow)
variable {n₀ d₀ : Nat} {bytes words : Bytes}
open HayateRustUllbcParameterServices (stringValue)
open HayateRustUllbcExit (branch)
open HayateRustUllbcForwardArguments (AtCall)
open HayateRustUllbcContextFrame (afterMoves)
open HayateRustUllbcDigestReturns (relocated)
open HayateRustUllbcForwardChoice (proceed)
variable {idx size : Nat} {tree expected dg : Output}
open HayateRustUllbcExit (asserted readBits success)
open HayateRustUllbcBindFrame (equal equal_eq)
open HayateRustUllbcRootLoads (preserve less less_eq)
open HayateRustUllbcBulkServices
open HayateRustUllbcFixedServices (fixed)
open HayateRustUllbcStatic (image)
open TranscriptFrame (littleEndian)
variable {cb : Nat}
open HayateRustUllbcBulkFrame (Scalar gold Row Group method serializeWords Stored Frame Loop)
variable {x : Group} {row : Row}
open HayateRustUllbcBulkLoads (load_context load_callback load_rows load_row load_vals)
open HayateRustUllbcForwardFrames (pop_flag)
open HayateRustUllbcHeap (operand)
open HayateRustUllbcMove (take)
open HayateRustUllbcRvalue (assign evaluate)
open HayateRustUllbcBulkConfig (Header)
open HayateRustUllbcHashState (decode bytes_iff)
open HayateRustUllbcBulkHeader (Writing)
open HayateRustUllbcBulkNext (More Done item)
open HayateRustUllbcBulkIndirect (indirect)
open HayateRustUllbcBulkBorrow (current)
open HayateRustUllbcFixedResponses (local_write)
open HayateRustUllbcBulkView (bytePtr Mapped)
variable {state : S}
open HayateRustUllbcBulkSingle (Pick)
open HayateRustUllbcBulkConfig (Selected)
open HayateRustUllbcBulkReserve (ReadyIter)
open HayateRustUllbcBulkForward (Child)
open HayateRustUllbcBulkExecution (output bytesOf)
open HayateRustUllbcParameterFrame (Recorded)
variable {f : List Scalar → Output}
open HayateRustUllbcBulkStage (At Reached Advanced target nextIndex route mode marked live)
open HayateRustUllbcPhases (Phase phases instructions)
open HayateRustUllbcBlock (beforeExit tick)
open HayateRustUllbcCapture (collect Write)
open HayateRustUllbcEval (tagOrBits)
open HayateRustUllbcBranchReads (Agrees)
variable {last : Heap} {reg tags : HayateRustMir.Register} {e : End} {svc : Service}
    {writes : List Write} {ph : Phase} {ps : List Phase} {rhs : HayateRustMir.Rhs}
open HayateRustUllbcRootStable (stable preserve_prefix)
open HayateRustUllbcRootMetadata (metadata load_meta)
open HayateRustUllbcBulkControl (located)

def watches (j k : Nat) :=
  (j = 3 ∧ k = 7) ∨ (j = 12 ∧ k = 0) ∨ (j = 19 ∧ k = 3) ∨
  (j = 22 ∧ k = 22) ∨ (j = 42 ∧ k = 5)

def wordAt (x : Group) (n j k : Nat) : Nat :=
  match j,k with
  | 3,7 => x.rows.length
  | 12,0 => x.total
  | 19,3 => 8
  | 22,22 => 0
  | 42,5 => if n < x.rows.length then 1 else 0
  | _,_ => 0

theorem value (hit : source method bb.number = some bb)
    (stage : At x cb base read f mem n (some bb.number))
    (next : At x cb base read f r.heap (nextIndex bb.number n) (target x n bb.number))
    (prior : ((phases method bb).take k).foldlM (tick svc) mem = some cur)
    (ticked : tick svc cur ph = some post)
    (phase : (phases method bb)[k]? = some ph)
    (tail : collect svc ((phases method bb).drop (k+1)) post = some (writes,last))
    (go : leave cleanup (checked method) (beforeExit method bb last) bb.exit = some (pc,r.heap))
    (pos : (instructions method bb)[k]? = some (.put d rhs))
    (loc : watches bb.number k) :
    tagOrBits (post (.localSlot d)) = some (wordAt x n bb.number k) := by
  rcases loc with ⟨eq,rfl⟩|⟨eq,rfl⟩|⟨eq,rfl⟩|⟨eq,rfl⟩|⟨eq,rfl⟩
  · rw [eq] at hit stage
    have here : source method 3 = some (raw method 3) := rfl
    cases here.symm.trans hit
    have op : (instructions method (raw method 3))[7]? = some (.put 11 .any) := rfl
    have get : (phases method (raw method 3))[7]? = some (metadata 3 82536 11) := rfl
    cases get.symm.trans phase
    cases op.symm.trans pos
    have safe : ((phases method (raw method 3)).take 7).all (stable 3) = true := by decide +kernel
    cases stage with
    | single fr =>
      rw [load_meta ((preserve_prefix safe prior).trans fr.blocks) ticked]
      rfl
  · rw [eq] at hit next
    have here : source method 12 = some (raw method 12) := rfl
    cases here.symm.trans hit
    have op : (instructions method (raw method 12))[0]? = some (.put 13 .any) := rfl
    cases op.symm.trans pos
    have nil : (phases method (raw method 12)).drop 1 = [] := rfl
    rw [nil] at tail
    cases tail
    have heap : post = r.heap := (Prod.mk.inj (Option.some.inj go)).2
    rw [heap]
    change At x cb base read f r.heap n (some 14) at next
    cases next with
    | sum _ len => rw [len]; rfl
  · rw [eq] at hit next
    have here : source method 19 = some (raw method 19) := rfl
    cases here.symm.trans hit
    have op : (instructions method (raw method 19))[3]? = some (.put 23 .any) := rfl
    cases op.symm.trans pos
    have nil : (phases method (raw method 19)).drop 4 = [] := rfl
    rw [nil] at tail
    cases tail
    have heap : post = r.heap := (Prod.mk.inj (Option.some.inj go)).2
    rw [heap]
    change At x cb base read f r.heap n (some 22) at next
    cases next with
    | header₀ fr => rw [fr.size]; rfl
  · rw [eq] at hit next
    have here : source method 22 = some (raw method 22) := rfl
    cases here.symm.trans hit
    have op : (instructions method (raw method 22))[22]? = some (.put 25 .any) := rfl
    cases op.symm.trans pos
    have nil : (phases method (raw method 22)).drop 23 = [] := rfl
    rw [nil] at tail
    cases tail
    have heap : post = r.heap := (Prod.mk.inj (Option.some.inj go)).2
    rw [heap]
    change At x cb base read f r.heap n (some 26) at next
    cases next with
    | written _ res => rw [res]; rfl
  · rw [eq] at hit next
    have here : source method 42 = some (raw method 42) := rfl
    cases here.symm.trans hit
    have op : (instructions method (raw method 42))[5]? = some (.put 44 .any) := rfl
    cases op.symm.trans pos
    have nil : (phases method (raw method 42)).drop 6 = [] := rfl
    rw [nil] at tail
    cases tail
    have heap : post = r.heap := (Prod.mk.inj (Option.some.inj go)).2
    rw [heap]
    change At x cb base read f r.heap n (some 46) at next
    cases next with
    | test opt =>
      rcases opt with more|⟨rfl,_,tag⟩
      · change _ = some (if n < x.rows.length then 1 else 0)
        rw [more.tag,ite_eq_left more.lt]; rfl
      change _ = some (if x.rows.length < x.rows.length then 1 else 0)
      rw [tag,ite_eq_right (Nat.lt_irrefl _)]; rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBulkLive
