module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBulkView

@[expose] public section
/-!
# Account for every byte appended to the destination vector
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBulkExtend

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

def prepared (mem : Heap) (row : Row) :=
  replace (replace (replace (replace (replace (replace mem
    (.localSlot 50) (ptr 24)) (.localSlot 51) (bytePtr row)) (.localSlot 54) .vacant)
    (.localSlot 53) .vacant) (.localSlot 50) .vacant) (.localSlot 51) .vacant

theorem arguments (fr : Mapped x cb base mem n row) :
    moves method 52 mem = some (request method 52 [ptr 24,bytePtr row],prepared mem row) := by
  let m := replace mem (.localSlot 50) (ptr 24)
  have src : m (.localSlot 52) =
      .pointer (address push row.start) (some (row.vals.length * 8)) := fr.src
  conv => lhs; rw [← overwrite fr.dest]
  change ((step m (.assign (.slot 51 28825) (.ref .shared (.deref (.slot 52 8114) 3196)
      (.copy (.metadata (.slot 52 8114) 827)))) >>= fun cur =>
    [Step.dead 54,.dead 53].foldlM step cur) >>= fun cur => prepare cur (site method 52)) = _
  rw [reborrow src]
  rfl

theorem appended (ok : Stored x cb base) (im : Mirror base mem)
    (buf₀ : mem (.localSlot 24) = x.vector n) (ix : x.rows[n]? = some row)
    (got : extend mem [ptr 24,bytePtr row] = some ans) :
    ans = HayateRustUllbcVectors.update (encode (x.buffer (n+1))) ∧
      (x.buffer (n+1)).length < 2^64 := by
  have prev : (rootAt 24).load mem = some (.vector (encode (x.buffer n))) := by
    change (mem (.localSlot 24)).present = _
    rw [buf₀]; rfl
  have hx := List.mem_of_getElem? ix
  rw [ptr,bytePtr,extend,prev,Nat.mul_div_cancel _ (by decide : 0 < 8)] at got
  simp only [Option.bind_eq_bind,Option.bind_some,load_vals ok im hx,HayateRustUllbcBulkLoads.bulk] at got
  change (if row.vals.length * 8 % 8 = 0 ∧
    (encode (x.buffer n) ++ encode (serializeWords row.vals)).length < 2^64 then
      some (HayateRustUllbcVectors.update (encode (x.buffer n) ++ encode (serializeWords row.vals)))
    else none) = some ans at got
  rw [HayateRustUllbcBulkBuffer.append ix] at got
  split at got
  · rename_i h
    exact ⟨(Option.some.inj got).symm,by simpa only [encode,List.length_map] using h.2⟩
  contradiction

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBulkExtend
