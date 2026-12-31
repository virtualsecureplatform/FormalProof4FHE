module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBulkReserve
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBulkBuffer

@[expose] public section
/-!
# Start the row loop with the serialized header and first position
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBulkEnter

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

open HayateRustUllbcBulkReserve (ReadyIter)
variable {state : S}
theorem iterate (fr : ReadyIter x cb base mem)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 34 mem s r) :
    ReadyIter x cb base r.heap ∧ r.pc = some 38 ∧
      r.heap (.localSlot 41) = x.iter 0 := by
  let m := afterMoves method 34 (replace mem (.localSlot 3) (.pointer x.addr (some x.rows.length)))
  have moved : moves method 34 mem = some (request method 34 [.pointer x.addr (some x.rows.length)],m) := by
    conv => lhs; rw [← overwrite fr.blocks]
    rfl
  have got : response codec p read s method 34 m [.pointer x.addr (some x.rows.length)] =
      some (⟨x.iter 0,[]⟩,s) := rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved got (changed := m) rfl
  rw [heap,pos]
  refine ⟨⟨?_,rfl,fr.callback,fr.buf⟩,rfl,rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem start (fr : ReadyIter x cb base mem) (it : mem (.localSlot 41) = x.iter 0)
    (ran : block h cleanup method (raw method 38) mem s = some r) :
    Loop x cb base r.heap 0 ∧ r.pc = some 42 := by
  rw [← overwrite it] at ran
  cases ran
  refine ⟨⟨?_,fr.callback,fr.buf,rfl,Nat.zero_le _,?_⟩,rfl⟩
  · intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl
  · change (x.tagged ++ []).length < 2^64
    rw [List.append_nil,HayateRustUllbcBulkBuffer.tagged_length]
    decide

theorem initialized (ok : Stored x cb base) (fr : Frame x base mem)
    (ran : run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup method gas (some 4) mem s = some (post,state)) :
    ∃ g m t, Loop x cb base m 0 ∧
      run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
        cleanup method g (some 42) m t = some (post,state) := by
  obtain ⟨_,r₄,b₄,run₄⟩ := proceed ran
  obtain ⟨fr₈,pos₄,it₄⟩ := HayateRustUllbcBulkSum.iterate fr b₄
  rw [pos₄] at run₄
  obtain ⟨_,r₈,b₈,run₈⟩ := proceed run₄
  obtain ⟨fr₁₂,pos₈,it₈⟩ := HayateRustUllbcBulkSum.map_lengths fr₈ it₄ b₈
  rw [pos₈] at run₈
  obtain ⟨_,r₁₂,b₁₂,run₁₂⟩ := proceed run₈
  obtain ⟨fr₁₄,pos₁₂,len₁₂⟩ := HayateRustUllbcBulkSum.sum ok fr₁₂ it₈ b₁₂
  rw [pos₁₂] at run₁₂
  obtain ⟨_,r₁₄,b₁₄,run₁₄⟩ := proceed run₁₂
  obtain ⟨fr₁₆,pos₁₄,cfg₁₄,len₁₄⟩ := HayateRustUllbcBulkConfig.config fr₁₄ len₁₂ b₁₄
  rw [pos₁₄] at run₁₄
  obtain ⟨_,r₁₆,b₁₆,run₁₆⟩ := proceed run₁₄
  obtain ⟨fr₁₈,pos₁₆,cfg₁₆,len₁₆⟩ := HayateRustUllbcBulkConfig.fixed_config fr₁₆ len₁₄ cfg₁₄ b₁₆
  rw [pos₁₆] at run₁₆
  obtain ⟨_,r₁₈,b₁₈,run₁₈⟩ := proceed run₁₆
  obtain ⟨fr₁₉,pos₁₈⟩ := HayateRustUllbcBulkConfig.select ok fr₁₈ len₁₆ cfg₁₆ b₁₈
  rw [pos₁₈] at run₁₈
  obtain ⟨_,r₁₉,b₁₉,run₁₉⟩ := proceed run₁₈
  obtain ⟨fr₂₂,pos₁₉⟩ := HayateRustUllbcBulkConfig.width fr₁₉ b₁₉
  rw [pos₁₉] at run₁₉
  obtain ⟨_,r₂₂,b₂₂,run₂₂⟩ := proceed run₁₉
  obtain ⟨fr₂₆,pos₂₂,res⟩ := HayateRustUllbcBulkHeader.header_call ok fr₂₂ b₂₂
  rw [pos₂₂] at run₂₂
  obtain ⟨_,r₂₆,b₂₆,run₂₆⟩ := proceed run₂₂
  obtain ⟨fr₃₀,pos₂₆,buf₀⟩ := HayateRustUllbcBulkReserve.expect fr₂₆ res b₂₆
  rw [pos₂₆] at run₂₆
  obtain ⟨_,r₃₀,b₃₀,run₃₀⟩ := proceed run₂₆
  obtain ⟨fr₃₄,pos₃₀⟩ := HayateRustUllbcBulkReserve.reserve fr₃₀ buf₀ b₃₀
  rw [pos₃₀] at run₃₀
  obtain ⟨_,r₃₄,b₃₄,run₃₄⟩ := proceed run₃₀
  obtain ⟨fr₃₈,pos₃₄,it⟩ := iterate fr₃₄ b₃₄
  rw [pos₃₄] at run₃₄
  obtain ⟨_,r₃₈,b₃₈,run₃₈⟩ := proceed run₃₄
  obtain ⟨loop,pos₃₈⟩ := start fr₃₈ it b₃₈
  rw [pos₃₈] at run₃₈
  exact ⟨_,_,_,loop,run₃₈⟩

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBulkEnter
