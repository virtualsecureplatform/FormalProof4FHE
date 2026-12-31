module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBulkHash

@[expose] public section
/-!
# Preserve the exact SHAKE digest through the two drops and return
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBulkFinish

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

theorem drop_hasher (safe : SafeDrop cleanup) (dg : mem (.localSlot 0) = digest z)
    (ran : block h cleanup method (raw method 58) mem s = some r) :
    r.pc = some 59 ∧ r.heap (.localSlot 0) = digest z := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  have term : (raw method 58).exit = .drop (.slot 55 1664) 1591 59 33 := rfl
  rw [term] at called go
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  rw [leave] at go
  obtain ⟨m,ok,same⟩ := Option.bind_eq_some_iff.mp go
  have pair := Prod.mk.inj (Option.some.inj same)
  rw [← pair.2]
  exact ⟨pair.1.symm,(HayateRustUllbcGuardTail.dropped safe rfl ok).trans dg⟩

theorem drop_vector (safe : SafeDrop cleanup) (dg : mem (.localSlot 0) = digest z)
    (ran : block h cleanup method (raw method 59) mem s = some r) :
    r.pc = some 60 ∧ r.heap (.localSlot 0) = digest z := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  have term : (raw method 59).exit = .drop (.slot 24 6361) 255 60 29 := rfl
  rw [term] at called go
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  rw [leave] at go
  obtain ⟨m,ok,same⟩ := Option.bind_eq_some_iff.mp go
  have pair := Prod.mk.inj (Option.some.inj same)
  rw [← pair.2]
  exact ⟨pair.1.symm,(HayateRustUllbcGuardTail.dropped safe rfl ok).trans dg⟩

theorem finish (dg : mem (.localSlot 0) = digest z)
    (ran : block h cleanup method (raw method 60) mem s = some r) :
    r.pc = none ∧ r.heap (.localSlot 0) = digest z := by
  rw [← overwrite dg] at ran
  cases ran
  exact ⟨rfl,rfl⟩

theorem finished (safe : SafeDrop cleanup) (fr : Done x mem)
    (ran : run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup method gas (some 49) mem s = some (post,state)) :
    post (.localSlot 0) = digest (read .shake (x.buffer x.rows.length)) := by
  obtain ⟨_,r₄₉,b₄₉,run₄₉⟩ := proceed ran
  obtain ⟨pos₄₉,vec,h,_⟩ := HayateRustUllbcBulkHash.new_hash (msg := x.buffer x.rows.length) fr.buf b₄₉
  rw [pos₄₉] at run₄₉
  obtain ⟨_,r₅₁,b₅₁,run₅₁⟩ := proceed run₄₉
  obtain ⟨pos₅₁,v₀,h₀,p₀,d₀⟩ := HayateRustUllbcBulkHash.deref vec h fr.fits b₅₁
  rw [pos₅₁] at run₅₁
  obtain ⟨_,r₅₄,b₅₄,run₅₄⟩ := proceed run₅₁
  obtain ⟨pos₅₄,owner₀,_⟩ := HayateRustUllbcBulkHash.absorb v₀ h₀ p₀ d₀ b₅₄
  rw [pos₅₄] at run₅₄
  obtain ⟨_,r₅₇,b₅₇,run₅₇⟩ := proceed run₅₄
  obtain ⟨pos₅₇,d₁,_⟩ := HayateRustUllbcBulkHash.reset owner₀ b₅₇
  rw [pos₅₇] at run₅₇
  obtain ⟨_,r₅₈,b₅₈,run₅₈⟩ := proceed run₅₇
  obtain ⟨pos₅₈,d₂⟩ := drop_hasher safe d₁ b₅₈
  rw [pos₅₈] at run₅₈
  obtain ⟨_,r₅₉,b₅₉,run₅₉⟩ := proceed run₅₈
  obtain ⟨pos₅₉,d₃⟩ := drop_vector safe d₂ b₅₉
  rw [pos₅₉] at run₅₉
  obtain ⟨_,r₆₀,b₆₀,run₆₀⟩ := proceed run₅₉
  obtain ⟨pos₆₀,d₄⟩ := finish d₃ b₆₀
  rw [pos₆₀] at run₆₀
  rw [run] at run₆₀
  rw [← (Prod.mk.inj (Option.some.inj run₆₀)).1]
  exact d₄

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBulkFinish
