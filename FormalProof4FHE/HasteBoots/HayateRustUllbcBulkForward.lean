module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBulkSingle

@[expose] public section
/-!
# Return the child digest for exactly one block
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBulkForward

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

open HayateRustUllbcBulkSingle (select sent values)

def Child (lib : Imports S) (cleanup : Dispose) (fuel : Nat) (x : Group) (base : Heap)
    (f : List Scalar → Output) : Prop :=
  ∀ ⦃row after d s final ans t⦄, x.rows = [row] → Mirror base after →
    HayateRustUllbcStack.Frame lib cleanup fuel d 166 s after (values x row)
      final ans t → final (.localSlot 0) = digest (f row.vals)

variable {state : S} {f : List Scalar → Output}

theorem returned (dg : mem (.localSlot 0) = digest z)
    (ran : block h cleanup method (raw method 10) mem s = some r) :
    r.pc = none ∧ r.heap (.localSlot 0) = digest z := by
  rw [← overwrite dg] at ran
  cases ran
  exact ⟨rfl,rfl⟩

theorem forward (ok : Stored x cb base) (fr : Frame x base mem) (one : x.rows = [row])
    (child : Child lib cleanup fuel x base f)
    (ran : run (handler lib cleanup fuel depth) cleanup method gas (some 3) mem s =
      some (post,state)) :
    post (.localSlot 0) = digest (f row.vals) := by
  obtain ⟨_,r₃,b₃,run₃⟩ := proceed ran
  obtain ⟨pick,pos⟩ := select fr b₃
  rw [pos] at run₃
  obtain ⟨_,r₆,b₆,run₆⟩ := proceed run₃
  obtain ⟨⟨req,after,d,last,ans,_,call₆,frame,_,write⟩,pos₆⟩ :=
    HayateRustUllbcBulkChild.singleton b₆
  obtain ⟨args,im⟩ := sent ok pick (by rw [one]; rfl : x.rows[0]? = some row) call₆
  rw [args] at frame
  have dig := (write _ (child one im frame)).2
  rw [pos₆] at run₆
  obtain ⟨_,r₁₀,b₁₀,run₁₀⟩ := proceed run₆
  obtain ⟨gone,res⟩ := returned (by rw [dig]; rfl :
    r₆.heap (.localSlot 0) = digest (f row.vals)) b₁₀
  rw [gone,run] at run₁₀
  rw [← (Prod.mk.inj (Option.some.inj run₁₀)).1]
  exact res

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBulkForward
