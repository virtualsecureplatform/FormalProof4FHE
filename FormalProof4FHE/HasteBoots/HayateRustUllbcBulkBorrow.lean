module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBulkNext
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBulkIndirect

@[expose] public section
/-!
# Read the iterator element and prepare the indirect call on the original row
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBulkBorrow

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

def prefix₀ (mem : Heap) (x : Group) (cb n : Nat) :=
  ([Step.live 48,.assign (.slot 48 82623) (.use (.copy (.field (.slot 44 82617)
    (.adt 1323 (some 1)) 0 111779)) true),.live 49,.live 50,
    .assign (.slot 50 76160) (.ref .twoPhase (.slot 24 6361) (.lit (.unit) 1353)),
    .live 51,.live 52,.live 53,.assign (.slot 53 82592) (.use (.copy (.slot 22 82592)) true),
    .live 54].foldlM step (replace (replace mem (.localSlot 44) (item x n))
      (.localSlot 22) (.function cb))).getD mem

def src := Place.deref (.slot 48 82623) 111780
def copy := Step.assign (.slot 84 29579) (.use (.copy src) false)

theorem select (ok : Stored x cb base) (fr : More x cb base mem n)
    (ix : x.rows[n]? = some row) :
    step (prefix₀ mem x cb n) copy =
      some (replace (prefix₀ mem x cb n) (.localSlot 84) row.borrow) := by
  let m := prefix₀ mem x cb n
  have im : Mirror base m := by
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl
  have rd : HayateRustUllbcHeap.read m src = some row.borrow := by
    change (x.element n).load m = _
    exact load_row ok im ix
  rw [copy,step,assign,evaluate,take,operand,rd]
  rfl

def current (mem : Heap) (x : Group) (cb n : Nat) (row : Row) :=
  replace (replace (replace (replace (prefix₀ mem x cb n)
    (.localSlot 84) row.borrow) (.localSlot 54) row.borrow) (.localSlot 53) .vacant)
    (.localSlot 54) .vacant

theorem borrow (ok : Stored x cb base) (fr : More x cb base mem n)
    (ix : x.rows[n]? = some row) :
    moves method 50 mem = some (indirect cb [row.borrow],current mem x cb n row) := by
  conv => lhs; rw [← overwrite fr.callback,← overwrite fr.tag]
  change ((step (prefix₀ mem x cb n) copy >>= fun m => step m (.assign (.slot 54 20848)
    (.ref .shared (.deref (.slot 84 29579) 2201) (.copy (.metadata (.slot 84 29579) 827))))
    >>= some) >>= fun cur => prepare cur (site method 50)) = _
  rw [select ok fr ix]
  have label : replace (prefix₀ mem x cb n) (.localSlot 84) row.borrow (.localSlot 84) =
      .pointer (address push row.start) (some row.vals.length) := rfl
  simp only [Option.bind_eq_bind,Option.bind_some,reborrow label]
  rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBulkBorrow
