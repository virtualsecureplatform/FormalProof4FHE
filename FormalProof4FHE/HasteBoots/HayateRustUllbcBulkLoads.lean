module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBulkFrame

@[expose] public section
/-!
# Recover the borrowed rows and callback from the caller heap
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBulkLoads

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

theorem load_context (ok : Stored x cb base) (im : Mirror base mem) :
    (address push x.context).load mem = some (digest x.ctx) := by
  rw [im.load,ok.context,Option.map_some,relocated]

theorem load_callback (ok : Stored x cb base) (im : Mirror base mem) :
    mem (.global 385) = image cb 385 := by
  have eq := im (.global 385)
  rw [ok.callback] at eq
  exact eq

theorem load_rows (ok : Stored x cb base) (im : Mirror base mem) :
    (Address.slice x.addr x.rows.length).load mem = some (.array (x.rows.map Row.borrow)) := by
  change (address push (.slice x.blocks x.rows.length)).load mem = _
  rw [im.load,ok.blocks,Option.map_some,value,map_eq,List.map_map]
  rfl

theorem load_row (ok : Stored x cb base) (im : Mirror base mem) (ix : x.rows[n]? = some row) :
    (x.element n).load mem = some row.borrow := by
  rw [Group.element,Address.load,load_rows ok im]
  change (do let v ← (x.rows.map Row.borrow)[n]?; v.present) = _
  rw [List.getElem?_map,ix]
  rfl

theorem load_vals (ok : Stored x cb base) (im : Mirror base mem) (hx : row ∈ x.rows) :
    (Address.slice (address push row.start) row.vals.length).load mem =
      some (.array (row.vals.map gold)) := by
  change (address push (.slice row.start row.vals.length)).load mem = _
  rw [im.load,ok.rows _ hx,Option.map_some,value,map_eq,List.map_map]
  rfl

theorem sizes (rows : List Row) :
    (rows.map Row.borrow).mapM Datum.metadata =
      some (rows.map fun a => a.vals.length) := by
  induction rows with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.mapM_cons,ih,List.map_cons]
    rfl

theorem total (rows : List Row) :
    (rows.map fun a => a.vals.length).sum = (rows.flatMap Row.vals).length := by
  induction rows with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,ih]

theorem bulk (ws : List Scalar) : (ws.map gold).mapM word =
    some (ws.map fun w => littleEndian 8 w.val) := by
  induction ws with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.mapM_cons,ih,List.map_cons]
    rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBulkLoads
