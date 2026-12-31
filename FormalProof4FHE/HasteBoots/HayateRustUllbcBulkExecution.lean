module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBulkFinish
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBulkForward

@[expose] public section
/-!
# A complete execution of the grouped plain leaf including the singleton fast path
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBulkExecution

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

open HayateRustUllbcBulkForward (Child forward)
open HayateRustUllbcBulkStart (first length_at_start choose)
open HayateRustUllbcBulkBuffer (complete no_wrap)
variable {f : List Scalar → Output}

/-- Exactly the release header and flattened Goldilocks payload. -/
def bytesOf (x : Group) :=
  header (utf8 "WHG1") (List.ofFn x.ctx) x.idx x.scalars.length ++ serializeWords x.scalars

def output (read : Read) (f : List Scalar → Output) (x : Group) : Output :=
  if x.rows.length = 1 then f x.scalars else read .shake (bytesOf x)

theorem grouped (safe : SafeDrop cleanup) (ok : Stored x cb base) (fr : Frame x base mem)
    (ran : run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup method gas (some 4) mem s = some (post,state)) :
    post (.localSlot 0) = digest (read .shake (bytesOf x)) := by
  obtain ⟨_,_,_,loop,run₄₂⟩ := HayateRustUllbcBulkEnter.initialized ok fr ran
  obtain ⟨_,_,_,last,run₄₉⟩ := HayateRustUllbcBulkLoop.scanned ok loop run₄₂
  have done := HayateRustUllbcBulkFinish.finished safe last run₄₉
  rw [complete,Group.tagged,no_wrap last.fits] at done
  exact done

/-- The callback branch, row loop, count, and result assignment all follow
    from execution. The only child premise applies to the actual singleton. -/
theorem execute (safe : SafeDrop cleanup) (ok : Stored x cb base)
    (bind : Child (libraryAt codec full eval p orders read env) cleanup fuel x base f)
    (ran : run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup method gas (some 0) (enter method base x.args) s = some (post,state)) :
    post (.localSlot 0) = digest (output read f x) := by
  obtain ⟨_,_,b₀,run₀⟩ := proceed ran
  obtain ⟨fr,pos,len₀⟩ := length_at_start (first x) b₀
  rw [pos] at run₀
  obtain ⟨_,_,b₂,run₂⟩ := proceed run₀
  obtain ⟨fr,⟨pos,one⟩|⟨pos,many⟩⟩ := choose ok fr len₀ b₂
  · obtain ⟨row,eq⟩ := List.length_eq_one_iff.mp one
    rw [pos] at run₂
    rw [output,ite_eq_left one,Group.scalars,eq,List.flatMap_singleton]
    exact forward ok fr eq bind run₂
  rw [pos] at run₂
  rw [output,ite_eq_right many]
  exact grouped safe ok fr run₂

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBulkExecution
