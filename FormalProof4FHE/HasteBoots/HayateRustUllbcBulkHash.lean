module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBulkLoop

@[expose] public section
/-!
# Absorb the exact byte vector and return SHAKE256-512
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBulkHash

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

open HayateRustUllbcFixedBorrows (sliceRef cleared)

open HayateRustUllbcParameterFrame (Recorded)

theorem new_hash (vec : mem (.localSlot 24) = .vector (encode msg))
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 49 mem s r) :
    r.pc = some 51 ∧ r.heap (.localSlot 24) = .vector (encode msg) ∧
      r.heap (.localSlot 55) = owner .shake [] ∧
      Recorded r method 49 [] ⟨owner .shake [],[]⟩ := by
  let m := afterMoves method 49 mem
  have moved : moves method 49 mem = some (request method 49 [],m) := rfl
  have got : response codec p read s method 49 m [] = some (⟨owner .shake [],[]⟩,s) := rfl
  obtain ⟨heap,pos,event⟩ := assigned_result (by decide +kernel) ran moved got (changed := m) rfl
  rw [heap,pos]
  exact ⟨rfl,vec,rfl,m,event⟩

theorem deref (vec : mem (.localSlot 24) = .vector (encode msg))
    (h : mem (.localSlot 55) = owner .shake []) (fit : msg.length < 2^64)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 51 mem s r) :
    r.pc = some 54 ∧ r.heap (.localSlot 24) = .vector (encode msg) ∧
      r.heap (.localSlot 55) = owner .shake [] ∧ r.heap (.localSlot 57) = ptr 55 ∧
      r.heap (.localSlot 59) = view 24 msg.length := by
  let m := afterMoves method 51 mem
  have moved : moves method 51 mem = some (request method 51 [ptr 24],m) := rfl
  have load : (rootAt 24).load m = some (.vector (encode msg)) := by
    rw [rootAt,Address.load,show m (.localSlot 24) = _ from vec]
    rfl
  have data : HayateRustUllbcVectors.borrowed m (rootAt 24) = some ⟨view 24 msg.length,[]⟩ := by
    apply HayateRustUllbcVectors.borrowed_iff.mpr
    refine ⟨_,load,?_,?_⟩ <;> simp only [view,encode,List.length_map,fit]
  have got : response codec p read s method 51 m [ptr 24] = some (⟨view 24 msg.length,[]⟩,s) := by
    change (HayateRustUllbcVectors.borrowed m (rootAt 24)).map _ = _
    rw [data]; rfl
  obtain ⟨heap,pos,event⟩ := assigned_result (by decide +kernel) ran moved got (changed := m) rfl
  rw [heap,pos]
  exact ⟨rfl,vec,h,rfl,rfl⟩

def borrowed (mem : Heap) (n : Nat) := edit mem [(58,view 24 n),(60,.vacant)]

theorem prepare_view (got : mem (.localSlot 59) = view 24 n) :
    (raw method 54).body.foldlM step mem = some (borrowed mem n) := by
  have f : step mem (sliceRef 58 19393 59 19396) =
      some (replace mem (.localSlot 58) (view 24 n)) := reborrow got
  change (step mem (sliceRef 58 19393 59 19396)).bind _ = _
  rw [f]
  rfl

theorem absorb (vec : mem (.localSlot 24) = .vector (encode msg))
    (h : mem (.localSlot 55) = owner .shake []) (hash : mem (.localSlot 57) = ptr 55)
    (data : mem (.localSlot 59) = view 24 msg.length)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 54 mem s r) :
    r.pc = some 57 ∧ r.heap (.localSlot 55) = owner .shake msg ∧
      Recorded r method 54 [ptr 55,view 24 msg.length] (update .shake msg (.tuple [])) := by
  let m := cleared (borrowed mem msg.length) 57 58
  let vs := [ptr 55,view 24 msg.length]
  have moved : moves method 54 mem = some (request method 54 vs,m) := by
    rw [moves,prepare_view data,Option.bind_eq_bind,Option.bind_some]
    dsimp only [m]
    rw [← overwrite hash]
    rfl
  have load : (rootAt 55).load m = some (owner .shake []) := by
    rw [rootAt,Address.load,show m (.localSlot 55) = _ from h]
    rfl
  have bytes : (Address.slice (rootAt 24) msg.length).load m = some (.array (encode msg)) := by
    have v : m (.localSlot 24) = .vector (encode msg) := vec
    simp only [rootAt,Address.load,v,Datum.present,Datum.elements,Option.bind_eq_bind,
      Option.bind_some,encode,List.length_map,Nat.le_refl,ite_true,← List.map_take,List.take_length]
  let ans := update .shake msg (.tuple [])
  have used : HayateRustUllbcHashState.eval read m .shake .update vs =
      some ans := update_iff.mpr ⟨[],msg,load,bytes,rfl⟩
  have ok : response codec p read s method 54 m vs = some (ans,s) := by
    change (HayateRustUllbcHashState.eval read m .shake .update vs).map (fun x => (x,s)) = _
    rw [used]
    rfl
  have write : effects m vs ans.changes =
      some (replace m (.localSlot 55) (owner .shake msg)) := effect_iff.mpr rfl
  obtain ⟨heap,pos,event⟩ := assigned_result (by decide +kernel) ran moved ok write
  rw [pos,heap]
  exact ⟨rfl,rfl,m,event⟩

theorem reset
    (receiver : mem (.localSlot 55) = owner .shake msg)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 57 mem s r) :
    r.pc = some 58 ∧ r.heap (.localSlot 0) = digest (read .shake msg) ∧
      Recorded r method 57 [ptr 55] (update .shake [] (digest (read .shake msg))) := by
  let m := afterMoves method 57 mem
  have moved : moves method 57 mem = some (request method 57 [ptr 55],m) := rfl
  let ans := update .shake [] (digest (read .shake msg))
  have load : (rootAt 55).load m = some (owner .shake msg) := by
    rw [rootAt,Address.load,show m (.localSlot 55) = _ from receiver]
    rfl
  have result : HayateRustUllbcHashState.eval read m .shake .reset [ptr 55] = some ans :=
    reset_iff.mpr ⟨msg,load,rfl⟩
  have ok : response codec p read s method 57 m [ptr 55] = some (ans,s) := by
    change (HayateRustUllbcHashState.eval read m .shake .reset [ptr 55]).map (fun x => (x,s)) = _
    rw [result]
    rfl
  have write : effects m [ptr 55] ans.changes =
      some (replace m (.localSlot 55) (owner .shake [])) := effect_iff.mpr rfl
  obtain ⟨heap,pos,event⟩ := assigned_result (by decide +kernel) ran moved ok write
  rw [pos,heap]
  exact ⟨rfl,rfl,m,event⟩

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBulkHash
