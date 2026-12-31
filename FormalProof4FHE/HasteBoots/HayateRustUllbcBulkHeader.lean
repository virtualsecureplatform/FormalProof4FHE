module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBulkConfig

@[expose] public section
/-!
# Read both borrowed arrays and both casts from the actual serialization tuple
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBulkHeader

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

def cast (k : Nat) := k % 2^64 % 2^64

theorem cast_eq (lt : n < 2^64) : cast n = n := by
  rw [cast,Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt lt]

def fields (x : Group) :=
  Datum.tuple [ptr 87,.pointer (address push x.context) none,.bits (cast x.idx),.bits (cast x.total)]

theorem decoded (ctx : Output) :
    (List.ofFn fun i => Datum.bits (ctx i).val).mapM decode = some (List.ofFn ctx) := by
  rw [bytes_iff,encode,List.map_ofFn]
  rfl

theorem encoded (ok : Stored x cb base) (im : Mirror base mem)
    (tup : (rootAt 27).load mem = some (fields x))
    (tag : (rootAt 87).load mem = some (.array (encode (utf8 "WHG1")))) :
    serialize mem [ptr 27,fixed] = some ⟨owned x.tagged,[]⟩ := by
  have fit : x.total < 2^64 := Nat.mod_lt _ (by decide)
  rw [fields,cast_eq ok.index,cast_eq fit] at tup
  rw [ptr,fixed,serialize,tup]
  simp only [ptr,Option.bind_eq_bind,Option.bind_some,tag,load_context ok im,digest,
    bytes_iff.mpr (rfl : encode (utf8 "WHG1") = _),decoded]
  rfl

structure Writing (x : Group) (cb : Nat) (base mem : Heap) : Prop where
  im : Mirror base mem
  blocks : mem (.localSlot 3) = .pointer x.addr (some x.rows.length)
  len₀ : mem (.localSlot 13) = .bits x.total
  callback : mem (.localSlot 22) = .function cb
  width : mem (.localSlot 23) = .bits 8

def prepared (mem : Heap) (x : Group) :=
  afterMoves method 22 (replace (replace (replace (replace mem (.localSlot 1)
    (.pointer (address push x.context) none)) (.localSlot 2) (.bits x.idx))
    (.localSlot 13) (.bits x.total)) (.localSlot 18) fixed)

set_option maxHeartbeats 6000000 in
theorem header_call (ok : Stored x cb base) (fr : Header x cb base mem)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 22 mem s r) :
    Writing x cb base r.heap ∧ r.pc = some 26 ∧
      r.heap (.localSlot 25) = owned x.tagged := by
  let m := prepared mem x
  have moved : moves method 22 mem = some (request method 22 [ptr 27,fixed],m) := by
    conv => lhs; rw [← overwrite fr.cfg,← overwrite fr.len₀,← overwrite fr.idx,← overwrite fr.ctx]
    rfl
  have im : Mirror base m := by
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl
  have got : response codec p read s method 22 m [ptr 27,fixed] =
      some (⟨owned x.tagged,[]⟩,s) := by
    change (serialize m [ptr 27,fixed]).map _ = _
    rw [encoded ok im rfl rfl]
    rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved got (changed := m) rfl
  rw [heap,pos]
  exact ⟨⟨preserve im _ _,fr.blocks,rfl,fr.callback,fr.size⟩,rfl,rfl⟩

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBulkHeader
