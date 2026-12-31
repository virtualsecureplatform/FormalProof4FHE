module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBulkIteration

@[expose] public section
/-!
# All successful row traversals produce exactly the concatenation
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBulkLoop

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

theorem scanned {mem : Heap} {n gas : Nat} {s : S} (ok : Stored x cb base) (fr : Loop x cb base mem n)
    (ran : run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup method gas (some 42) mem s = some (post,state)) :
    ∃ g m t, Done x m ∧
      run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
        cleanup method g (some 49) m t = some (post,state) := by
  obtain ⟨_,r₄₂,b₄₂,run₄₂⟩ := proceed ran
  obtain ⟨pos₄₂,next₀⟩ := HayateRustUllbcBulkNext.advance_one fr b₄₂
  rw [pos₄₂] at run₄₂
  obtain ⟨_,r₄₆,b₄₆,run₄₆⟩ := proceed run₄₂
  rcases next₀ with more|⟨_,done,tag⟩
  · obtain ⟨fr₅₀,pos₄₆⟩ := HayateRustUllbcBulkNext.more more b₄₆
    rw [pos₄₆] at run₄₆
    have ix := List.getElem?_eq_getElem more.lt
    obtain ⟨_,r₅₀,b₅₀,run₅₀⟩ := proceed run₄₆
    obtain ⟨fr₅₂,pos₅₀⟩ := HayateRustUllbcBulkView.view_call ok fr₅₀ ix b₅₀
    rw [pos₅₀] at run₅₀
    obtain ⟨_,r₅₂,b₅₂,run₅₂⟩ := proceed run₅₀
    obtain ⟨fr₅₅,pos₅₂⟩ := HayateRustUllbcBulkIteration.append_one ok fr₅₂ b₅₂
    rw [pos₅₂] at run₅₂
    obtain ⟨_,r₅₅,b₅₅,run₅₅⟩ := proceed run₅₂
    obtain ⟨loop,pos₅₅⟩ := HayateRustUllbcBulkIteration.again fr₅₅ b₅₅
    rw [pos₅₅] at run₅₅
    exact scanned ok loop run₅₅
  obtain ⟨tail,pos₄₆⟩ := HayateRustUllbcBulkNext.done done tag b₄₆
  rw [pos₄₆] at run₄₆
  exact ⟨_,_,_,tail,run₄₆⟩
termination_by x.rows.length - n
decreasing_by have := more.lt; omega

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBulkLoop
