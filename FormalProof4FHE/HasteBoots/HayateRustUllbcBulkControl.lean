module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBulkStage

@[expose] public section
/-!
# The singleton and iterator branches select their exact successors
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBulkControl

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

theorem located (hit : source method bb.number = some bb) (here : bb.number ∈ route) :
    bb = raw method 0 ∨
    bb = raw method 2 ∨
    bb = raw method 3 ∨
    bb = raw method 4 ∨
    bb = raw method 6 ∨
    bb = raw method 8 ∨
    bb = raw method 10 ∨
    bb = raw method 12 ∨
    bb = raw method 14 ∨
    bb = raw method 16 ∨
    bb = raw method 18 ∨
    bb = raw method 19 ∨
    bb = raw method 22 ∨
    bb = raw method 26 ∨
    bb = raw method 30 ∨
    bb = raw method 34 ∨
    bb = raw method 38 ∨
    bb = raw method 42 ∨
    bb = raw method 46 ∨
    bb = raw method 49 ∨
    bb = raw method 50 ∨
    bb = raw method 51 ∨
    bb = raw method 52 ∨
    bb = raw method 54 ∨
    bb = raw method 55 ∨
    bb = raw method 57 ∨
    bb = raw method 58 ∨
    bb = raw method 59 ∨
    bb = raw method 60 := by
  have h := List.mem_map_of_mem (f := source method) here
  rw [hit] at h
  have eq : route.map (source method) =
      [raw method 0,
        raw method 2,
        raw method 3,
        raw method 4,
        raw method 6,
        raw method 8,
        raw method 10,
        raw method 12,
        raw method 14,
        raw method 16,
        raw method 18,
        raw method 19,
        raw method 22,
        raw method 26,
        raw method 30,
        raw method 34,
        raw method 38,
        raw method 42,
        raw method 46,
        raw method 49,
        raw method 50,
        raw method 51,
        raw method 52,
        raw method 54,
        raw method 55,
        raw method 57,
        raw method 58,
        raw method 59,
        raw method 60].map some := rfl
  rw [eq] at h
  simpa only [List.map_cons,List.map_nil,List.mem_cons,Option.some.injEq,
    List.not_mem_nil,or_false] using h

theorem tested (ok : Stored x cb base) (fr : Frame x base mem)
    (len : mem (.localSlot 5) = .bits x.rows.length)
    (ran : block h cleanup method (raw method 2) mem s = some r) :
    Advanced x cb base read f n 2 r := by
  obtain ⟨fr,⟨pos,one⟩|⟨pos,many⟩⟩ := HayateRustUllbcBulkStart.choose ok fr len ran
  · rw [Advanced,pos,target,ite_eq_left one]
    exact ⟨rfl,⟨one,.single fr⟩,trivial⟩
  rw [Advanced,pos,target,ite_eq_right many]
  exact ⟨rfl,⟨many,.grouped fr⟩,trivial⟩

theorem fast (one : x.rows.length = 1) (ok : Stored x cb base) (fr : Pick x base mem)
    (bind : Child lib cleanup fuel x base f)
    (ran : block (handler lib cleanup fuel depth) cleanup method (raw method 6) mem s = some r) :
    r.heap (.localSlot 0) = digest (output read f x) ∧ r.pc = some 10 := by
  obtain ⟨row,eq⟩ := List.length_eq_one_iff.mp one
  obtain ⟨⟨_,_,_,_,_,_,call₆,frame,_,write⟩,pos⟩ := HayateRustUllbcBulkChild.singleton ran
  obtain ⟨vals,im⟩ := HayateRustUllbcBulkSingle.sent ok fr
    (by rw [eq]; rfl : x.rows[0]? = some row) call₆
  rw [vals] at frame
  rw [(write _ (bind eq im frame)).2,output,ite_eq_left one,Group.scalars,eq,List.flatMap_singleton]
  exact ⟨rfl,pos⟩

theorem test (many : x.rows.length ≠ 1)
    (opt : More x cb base mem n ∨ (n = x.rows.length ∧ Done x mem ∧
      mem (.localSlot 44) = HayateRustUllbcBulkNext.done₀))
    (ran : block h cleanup method (raw method 46) mem s = some r) :
    Advanced x cb base read f n 46 r := by
  rcases opt with more|⟨rfl,done,tag⟩
  · obtain ⟨fr,pos⟩ := HayateRustUllbcBulkNext.more more ran
    rw [Advanced,pos,target,ite_eq_left more.lt]
    exact ⟨rfl,⟨many,.more fr⟩,trivial⟩
  obtain ⟨fr,pos⟩ := HayateRustUllbcBulkNext.done done tag ran
  rw [Advanced,pos,target,ite_eq_right (Nat.lt_irrefl _)]
  exact ⟨rfl,⟨many,.end₀ fr⟩,trivial⟩

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBulkControl
