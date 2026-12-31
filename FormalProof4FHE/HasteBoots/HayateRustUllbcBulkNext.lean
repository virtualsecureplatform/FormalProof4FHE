module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBulkEnter

@[expose] public section
/-!
# Derive the iterator position, option discriminant and branch
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBulkNext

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

def item (x : Group) (n : Nat) := Datum.data 1323 (some 1) [.pointer (x.element n) none]
def done₀ := Datum.data 1323 (some 0) []

structure More (x : Group) (cb : Nat) (base mem : Heap) (n : Nat) : Prop where
  im : Mirror base mem
  callback : mem (.localSlot 22) = .function cb
  buf : mem (.localSlot 24) = x.vector n
  iter : mem (.localSlot 43) = x.iter (n+1)
  lt : n < x.rows.length
  tag : mem (.localSlot 44) = item x n

structure Done (x : Group) (mem : Heap) : Prop where
  buf : mem (.localSlot 24) = x.vector x.rows.length
  fits : (x.buffer x.rows.length).length < 2^64

theorem advance_one (fr : Loop x cb base mem n)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 42 mem s r) :
    r.pc = some 46 ∧ (More x cb base r.heap n ∨
      (n = x.rows.length ∧ Done x r.heap ∧ r.heap (.localSlot 44) = done₀)) := by
  let m := afterMoves method 42 mem
  have moved : moves method 42 mem = some (request method 42 [ptr 43],m) := rfl
  have it : (rootAt 43).load m = some (x.iter n) := by
    change (mem (.localSlot 43)).present = _
    rw [fr.iter]
    rfl
  have reply : response codec p read s method 42 m [ptr 43] =
      some (advance x.addr x.rows.length n,s) := by
    change (stepIter m [Datum.pointer (rootAt 43) none]).map _ = _
    rw [stepIter,it]
    rfl
  by_cases lt : n < x.rows.length
  · rw [advance,ite_eq_left lt] at reply
    obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved reply
      (changed := replace m (.localSlot 43) (x.iter (n+1))) rfl
    rw [heap,pos]
    refine ⟨rfl,.inl ⟨?_,fr.callback,fr.buf,rfl,lt,rfl⟩⟩
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl
  rw [advance,ite_eq_right lt] at reply
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved reply (changed := m) rfl
  have eq := Nat.le_antisymm fr.le (Nat.le_of_not_gt lt)
  subst n
  rw [heap,pos]
  exact ⟨rfl,.inr ⟨rfl,⟨fr.buf,fr.fits⟩,rfl⟩⟩

theorem more (fr : More x cb base mem n)
    (ran : block h cleanup method (raw method 46) mem s = some r) :
    More x cb base r.heap n ∧ r.pc = some 50 := by
  rw [← overwrite fr.tag] at ran
  cases ran
  refine ⟨⟨?_,fr.callback,fr.buf,fr.iter,fr.lt,rfl⟩,rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem done (fr : Done x mem) (tag : mem (.localSlot 44) = done₀)
    (ran : block h cleanup method (raw method 46) mem s = some r) :
    Done x r.heap ∧ r.pc = some 49 := by
  rw [← overwrite tag] at ran
  cases ran
  exact ⟨⟨fr.buf,fr.fits⟩,rfl⟩

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBulkNext
