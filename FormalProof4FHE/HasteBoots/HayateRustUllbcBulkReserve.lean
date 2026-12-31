module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBulkHeader

@[expose] public section
/-!
# Unwrap the serialized header and follow the reserve operation
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBulkReserve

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

def label := HayateRustUllbcStatic.text "WHIR group leaf header serialization"

theorem expect (fr : Writing x cb base mem)
    (res : mem (.localSlot 25) = owned x.tagged)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 26 mem s r) :
    Writing x cb base r.heap ∧ r.pc = some 30 ∧
      r.heap (.localSlot 24) = x.vector 0 := by
  let m := afterMoves method 26 (replace mem (.localSlot 25) (owned x.tagged))
  have moved : moves method 26 mem = some (request method 26 [owned x.tagged,label],m) := by
    conv => lhs; rw [← overwrite res]
    rfl
  have got : response codec p read s method 26 m [owned x.tagged,label] =
      some (⟨x.vector 0,[]⟩,s) := rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved got (changed := m) rfl
  rw [heap,pos]
  refine ⟨⟨?_,fr.blocks,fr.len₀,fr.callback,fr.width⟩,rfl,rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

def capacity (k : Nat) :=
  (HayateRustWordEval.apply (BitVec.ofNat 64 k) (BitVec.ofNat 64 8) .mul).toNat

structure ReadyIter (x : Group) (cb : Nat) (base mem : Heap) : Prop where
  im : Mirror base mem
  blocks : mem (.localSlot 3) = .pointer x.addr (some x.rows.length)
  callback : mem (.localSlot 22) = .function cb
  buf : mem (.localSlot 24) = x.vector 0

theorem reserve (fr : Writing x cb base mem)
    (buf₀ : mem (.localSlot 24) = x.vector 0)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 30 mem s r) :
    ReadyIter x cb base r.heap ∧ r.pc = some 34 := by
  let m := afterMoves method 30 (replace (replace mem (.localSlot 13) (.bits x.total))
    (.localSlot 23) (.bits 8))
  have moved : moves method 30 mem =
      some (request method 30 [ptr 24,.bits (capacity x.total)],m) := by
    conv => lhs; rw [← overwrite fr.width,← overwrite fr.len₀]
    rfl
  obtain ⟨ans,out,got,used,heap,pos,_⟩ := replied (by decide +kernel) ran moved
  change (HayateRustUllbcVectors.eval m .reserve [ptr 24,.bits (capacity x.total)]).map
    (fun a => (a,s)) = some (ans,r.state) at got
  obtain ⟨res,c,eq⟩ := Option.map_eq_some_iff.mp got
  obtain ⟨_,_,_,val⟩ := HayateRustUllbcVectors.reservation c
  rw [← (Prod.mk.inj eq).1,val] at used
  cases used
  rw [heap,pos]
  refine ⟨⟨?_,fr.blocks,fr.callback,buf₀⟩,rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBulkReserve
