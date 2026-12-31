module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBulkFrame

@[expose] public section
/-!
# The full byte buffer and exactness of the wrapping length sum
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBulkBuffer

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

theorem tagged_length (x : Group) : x.tagged.length = 84 := by
  rw [Group.tagged,header,List.length_append,List.length_append,List.length_append,
    List.length_ofFn,TranscriptFrame.littleEndian_length,TranscriptFrame.littleEndian_length]
  rfl

theorem payload_length (ws : List Scalar) : (serializeWords ws).length = ws.length * 8 := by
  induction ws with
  | nil => rfl
  | cons a l ih =>
    rw [serializeWords,List.flatMap_cons,List.length_append,TranscriptFrame.littleEndian_length]
    rw [serializeWords] at ih
    rw [ih,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem append (ix : x.rows[n]? = some row) :
    encode (x.buffer n) ++ encode (serializeWords row.vals) = encode (x.buffer (n+1)) := by
  have lt := (List.getElem?_eq_some_iff.mp ix).choose
  have same : x.rows[n] = row := by simpa only [List.getElem?_eq_getElem lt,Option.some.injEq] using ix
  rw [Group.buffer,Group.buffer,List.take_succ_eq_append_getElem lt,same,
    List.flatMap_append,List.flatMap_singleton,serializeWords,serializeWords,serializeWords,
    List.flatMap_append,← List.append_assoc,encode,encode,encode,← List.map_append]

theorem complete (x : Group) :
    x.buffer x.rows.length = x.tagged ++ serializeWords x.scalars := by
  rw [Group.buffer,List.take_length]
  rfl

/-- Success of the vector growth checks rules out overflow in the earlier
    usize sum. This also covers an empty group and empty constituent slices. -/
theorem no_wrap (fits : (x.buffer x.rows.length).length < 2^64) :
    x.total = x.scalars.length := by
  rw [complete,List.length_append,tagged_length,payload_length] at fits
  exact Nat.mod_eq_of_lt (by omega : x.scalars.length < 2^64)

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBulkBuffer
