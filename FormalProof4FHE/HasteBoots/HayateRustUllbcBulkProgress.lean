module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBulkControl

@[expose] public section
/-!
# Every source block advances the raw heap invariant and reports its hash calls
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBulkProgress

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

set_option maxHeartbeats 9000000 in
theorem progress (safe : SafeDrop cleanup) (ok : Stored x cb base)
    (bind : Child (libraryAt codec full eval p orders read env) cleanup fuel x base f)
    (stage : Reached x cb base read f mem n (some j))
    (ran : Ran codec full eval p orders read env cleanup fuel depth method j mem s r) :
    Advanced x cb base read f n j r := by
  obtain ⟨side,at₀⟩ := stage
  cases at₀ with
  | start fr =>
    obtain ⟨fr,pos,len⟩ := HayateRustUllbcBulkStart.length_at_start fr ran
    rw [Advanced,pos]
    exact ⟨rfl,⟨side,.tested fr len⟩,trivial⟩
  | tested fr len =>
    exact HayateRustUllbcBulkControl.tested ok fr len ran
  | single fr =>
    obtain ⟨fr,pos⟩ := HayateRustUllbcBulkSingle.select fr ran
    rw [Advanced,pos]
    exact ⟨rfl,⟨side,.child fr⟩,trivial⟩
  | grouped fr =>
    obtain ⟨fr,pos,it⟩ := HayateRustUllbcBulkSum.iterate fr ran
    rw [Advanced,pos]
    exact ⟨rfl,⟨side,.iter fr it⟩,trivial⟩
  | child fr =>
    obtain ⟨dg,pos⟩ := HayateRustUllbcBulkControl.fast (read := read) side ok fr bind ran
    rw [Advanced,pos]
    exact ⟨rfl,⟨side,.fast dg⟩,trivial⟩
  | iter fr it =>
    obtain ⟨fr,pos,it⟩ := HayateRustUllbcBulkSum.map_lengths fr it ran
    rw [Advanced,pos]
    exact ⟨rfl,⟨side,.map fr it⟩,trivial⟩
  | fast dg =>
    obtain ⟨pos,dg⟩ := HayateRustUllbcBulkForward.returned dg ran
    rw [Advanced,pos]
    exact ⟨rfl,⟨trivial,.returned dg⟩,trivial⟩
  | map fr it =>
    obtain ⟨fr,pos,len⟩ := HayateRustUllbcBulkSum.sum ok fr it ran
    rw [Advanced,pos]
    exact ⟨rfl,⟨side,.sum fr len⟩,trivial⟩
  | sum fr len =>
    obtain ⟨fr,pos,cfg,len⟩ := HayateRustUllbcBulkConfig.config fr len ran
    rw [Advanced,pos]
    exact ⟨rfl,⟨side,.standard₀ fr cfg len⟩,trivial⟩
  | standard₀ fr cfg len =>
    obtain ⟨fr,pos,cfg,len⟩ := HayateRustUllbcBulkConfig.fixed_config fr len cfg ran
    rw [Advanced,pos]
    exact ⟨rfl,⟨side,.config fr cfg len⟩,trivial⟩
  | config fr cfg len =>
    obtain ⟨fr,pos⟩ := HayateRustUllbcBulkConfig.select ok fr len cfg ran
    rw [Advanced,pos]
    exact ⟨rfl,⟨side,.fixed₀ fr⟩,trivial⟩
  | fixed₀ fr =>
    obtain ⟨fr,pos⟩ := HayateRustUllbcBulkConfig.width fr ran
    rw [Advanced,pos]
    exact ⟨rfl,⟨side,.header₀ fr⟩,trivial⟩
  | header₀ fr =>
    obtain ⟨fr,pos,res⟩ := HayateRustUllbcBulkHeader.header_call ok fr ran
    rw [Advanced,pos]
    exact ⟨rfl,⟨side,.written fr res⟩,trivial⟩
  | written fr res =>
    obtain ⟨fr,pos,buf⟩ := HayateRustUllbcBulkReserve.expect fr res ran
    rw [Advanced,pos]
    exact ⟨rfl,⟨side,.reserved fr buf⟩,trivial⟩
  | reserved fr buf =>
    obtain ⟨fr,pos⟩ := HayateRustUllbcBulkReserve.reserve fr buf ran
    rw [Advanced,pos]
    exact ⟨rfl,⟨side,.begin₀ fr rfl⟩,trivial⟩
  | begin₀ fr zero =>
    obtain ⟨fr,pos,it⟩ := HayateRustUllbcBulkEnter.iterate fr ran
    rw [Advanced,pos]
    exact ⟨rfl,⟨side,.first fr it zero⟩,trivial⟩
  | first fr it zero =>
    subst n
    obtain ⟨fr,pos⟩ := HayateRustUllbcBulkEnter.start fr it ran
    rw [Advanced,pos]
    exact ⟨rfl,⟨side,.loop fr⟩,trivial⟩
  | loop fr =>
    obtain ⟨pos,opt⟩ := HayateRustUllbcBulkNext.advance_one fr ran
    rw [Advanced,pos]
    exact ⟨rfl,⟨side,.test opt⟩,trivial⟩
  | test opt =>
    exact HayateRustUllbcBulkControl.test side opt ran
  | end₀ fr =>
    obtain ⟨pos,vec,h,event⟩ := HayateRustUllbcBulkHash.new_hash
      (msg := x.buffer x.rows.length) fr.buf ran
    have fit := fr.fits
    have eq : x.buffer x.rows.length = bytesOf x := by
      rw [HayateRustUllbcBulkBuffer.complete,Group.tagged,HayateRustUllbcBulkBuffer.no_wrap fit]
      rfl
    rw [eq] at vec fit
    rw [Advanced,pos]
    exact ⟨rfl,⟨side,.new₀ vec h fit⟩,event⟩
  | more fr =>
    obtain ⟨fr,pos⟩ := HayateRustUllbcBulkView.view_call ok fr (List.getElem?_eq_getElem fr.lt) ran
    rw [Advanced,pos]
    exact ⟨rfl,⟨side,.mapped _ fr⟩,trivial⟩
  | new₀ vec h fit =>
    obtain ⟨pos,vec,h,p,d⟩ := HayateRustUllbcBulkHash.deref vec h fit ran
    rw [Advanced,pos]
    exact ⟨rfl,⟨side,.absorb vec h p d⟩,trivial⟩
  | mapped row fr =>
    obtain ⟨fr,pos⟩ := HayateRustUllbcBulkIteration.append_one ok fr ran
    rw [Advanced,pos]
    exact ⟨rfl,⟨side,.again fr⟩,trivial⟩
  | absorb vec h p d =>
    obtain ⟨pos,h,event⟩ := HayateRustUllbcBulkHash.absorb vec h p d ran
    rw [Advanced,pos]
    exact ⟨rfl,⟨side,.reset h⟩,event⟩
  | again fr =>
    obtain ⟨fr,pos⟩ := HayateRustUllbcBulkIteration.again fr ran
    rw [Advanced,pos]
    exact ⟨rfl,⟨side,.loop fr⟩,trivial⟩
  | reset h =>
    obtain ⟨pos,dg,event⟩ := HayateRustUllbcBulkHash.reset h ran
    have many : x.rows.length ≠ 1 := side
    rw [Advanced,pos]
    refine ⟨rfl,⟨side,.drop₀ ?_⟩,event⟩
    rw [output,ite_eq_right many]
    exact dg
  | drop₀ dg =>
    obtain ⟨pos,dg⟩ := HayateRustUllbcBulkFinish.drop_hasher safe dg ran
    rw [Advanced,pos]
    exact ⟨rfl,⟨side,.drop₁ dg⟩,trivial⟩
  | drop₁ dg =>
    obtain ⟨pos,dg⟩ := HayateRustUllbcBulkFinish.drop_vector safe dg ran
    rw [Advanced,pos]
    exact ⟨rfl,⟨side,.finish dg⟩,trivial⟩
  | finish dg =>
    obtain ⟨pos,dg⟩ := HayateRustUllbcBulkFinish.finish dg ran
    rw [Advanced,pos]
    exact ⟨rfl,⟨trivial,.returned dg⟩,trivial⟩

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBulkProgress
