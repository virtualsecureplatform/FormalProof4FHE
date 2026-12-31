module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBulkBorrow

@[expose] public section
/-!
# Constrain the actual return from the indirect byte-view operation
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBulkView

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

def bytePtr (row : Row) := Datum.pointer (address push row.start) (some (row.vals.length * 8))

structure Mapped (x : Group) (cb : Nat) (base mem : Heap) (n : Nat) (row : Row) : Prop where
  im : Mirror base mem
  callback : mem (.localSlot 22) = .function cb
  buf : mem (.localSlot 24) = x.vector n
  iter : mem (.localSlot 43) = x.iter (n+1)
  ix : x.rows[n]? = some row
  dest : mem (.localSlot 50) = ptr 24
  src : mem (.localSlot 52) = bytePtr row

theorem selected (ok : Stored x cb base) (im : Mirror base mem)
    (got : HayateRustUllbcBulkIndirect.returned cb s mem [row.borrow] = some (ans,s')) :
    ans = ⟨bytePtr row,[]⟩ := by
  obtain ⟨v,r,e⟩ := Option.map_eq_some_iff.mp got
  rw [Row.borrow,bytesView,load_callback ok im] at r
  change (if cb = cb ∧ row.vals.length * 8 < 2^64 then some (⟨bytePtr row,[]⟩ : Reply)
    else none) = some v at r
  split at r
  · cases r
    exact (Prod.mk.inj e).1.symm
  contradiction

theorem view_call (ok : Stored x cb base) (fr : More x cb base mem n)
    (ix : x.rows[n]? = some row)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 50 mem s r) :
    Mapped x cb base r.heap n row ∧ r.pc = some 52 := by
  let m := current mem x cb n row
  have im : Mirror base m := by
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl
  obtain ⟨ans,changed,got,used,wrote,pos,_⟩ := HayateRustUllbcBulkIndirect.called ran
    (HayateRustUllbcBulkBorrow.borrow ok fr ix)
  have eq := selected ok im got
  rw [eq] at used wrote
  cases used
  have dst : (site method 50).dest.direct = some 52 := rfl
  rw [local_write dst wrote]
  exact ⟨⟨preserve im _ _,rfl,fr.buf,fr.iter,ix,rfl,rfl⟩,pos⟩

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBulkView
