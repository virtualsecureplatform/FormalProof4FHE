module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcStackedFrame

@[expose] public section
/-!
# Byte-exact updates of a borrowed SHAKE accumulator
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcStackedHash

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
set_option maxHeartbeats 3200000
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
variable {n₀ d₀ : Nat} {bytes : Bytes}
open HayateRustUllbcParameterServices (stringValue)
open HayateRustUllbcExit (branch)
open HayateRustUllbcForwardArguments (AtCall)
open HayateRustUllbcContextFrame (afterMoves)
open HayateRustUllbcDigestReturns (relocated)
open HayateRustUllbcForwardChoice (proceed)
variable {idx size : Nat} {expected dg : Output}

open HayateRustUllbcFixedDrops (Owned)
open HayateRustUllbcPathData (Tree path path_owned owned_value)
open HayateRustUllbcExit (success)
open HayateRustUllbcVectors (items)
variable {row : List Datum} {ds : List Output}
open HayateRustUllbcStackedServices renaming bytes → wordArray
open HayateRustUllbcDigestAdapters (field as_ref)
open TranscriptFrame (littleEndian)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcWriteback (reply reply_iff)

/-- SHAKE absorbs the exact slice left by the argument moves. Retain
    the receipt, including its post-move heap, for replay at the visit. -/
theorem absorb (loc : (i,j) ∈ sites) (which : decl i j = 62)
    (ran : Ran codec full eval p orders read env cleanup fuel depth i j mem s r)
    (moved : moves i j mem = some (request i j [ptr d,.pointer a (some n)],after))
    (hash : after (.localSlot d) = owner .shake msg)
    (body : (Address.slice a n).load after = some (.array (encode data))) :
    r.heap = replace (replace after (.localSlot d) (owner .shake (msg ++ data)))
      (.localSlot (dst i j)) (.tuple []) ∧ r.pc = some (next i j) ∧
    r.receipt = some ⟨after,request i j [ptr d,.pointer a (some n)],
      update .shake (msg ++ data) (.tuple [])⟩ := by
  let vs := [ptr d,Datum.pointer a (some n)]
  let ans := update .shake (msg ++ data) (.tuple [])
  have h : (rootAt d).load after = some (owner .shake msg) := by
    rw [rootAt,Address.load,hash]
    rfl
  have used : HayateRustUllbcHashState.eval read after .shake .update vs =
      some ans := update_iff.mpr ⟨msg,data,h,body,rfl⟩
  have ok : response codec p read s i j after vs = some (ans,s) := by
    rw [response,which]
    change (HayateRustUllbcHashState.eval read after .shake .update vs).map _ = _
    rw [used]
    rfl
  have write : effects after vs ans.changes =
      some (replace after (.localSlot d) (owner .shake (msg ++ data))) := effect_iff.mpr rfl
  exact assigned_result loc ran moved ok write

theorem reset (loc : (i,j) ∈ sites) (which : decl i j = 64)
    (ran : Ran codec full eval p orders read env cleanup fuel depth i j mem s r)
    (moved : moves i j mem = some (request i j [ptr d],after))
    (hash : after (.localSlot d) = owner .shake msg) :
    r.heap = replace (replace after (.localSlot d) (owner .shake []))
      (.localSlot (dst i j)) (digest (read .shake msg)) ∧ r.pc = some (next i j) ∧
    r.receipt = some ⟨after,request i j [ptr d],
      update .shake [] (digest (read .shake msg))⟩ := by
  let ans := update .shake [] (digest (read .shake msg))
  have h : (rootAt d).load after = some (owner .shake msg) := by
    rw [rootAt,Address.load,hash]
    rfl
  have used : HayateRustUllbcHashState.eval read after .shake .reset [ptr d] =
      some ans := reset_iff.mpr ⟨msg,h,rfl⟩
  have ok : response codec p read s i j after [ptr d] = some (ans,s) := by
    rw [response,which]
    change (HayateRustUllbcHashState.eval read after .shake .reset [ptr d]).map _ = _
    rw [used]
    rfl
  have write : effects after [ptr d] ans.changes =
      some (replace after (.localSlot d) (owner .shake [])) := effect_iff.mpr rfl
  exact assigned_result loc ran moved ok write

theorem slice {n : Nat} (arr : a.load mem = some (.array (encode msg)))
    (len : msg.length = n) :
    (Address.slice a n).load mem = some (.array (encode msg)) := by
  rw [Address.load,arr,← len]
  simp [Datum.elements, encode]

theorem local_slice (arr : mem (.localSlot d) = .array (encode msg))
    (len : msg.length = n) :
    (Address.slice (rootAt d) n).load mem = some (.array (encode msg)) := by
  apply slice _ len
  rw [rootAt,Address.load,arr]
  rfl

theorem digest_slice (arr : a.load mem = some (digest z)) :
    (Address.slice (field a) 64).load mem = some (.array (encode (List.ofFn z))) := by
  apply slice _ (List.length_ofFn)
  rw [field,Address.load,arr]
  rw [encode,List.map_ofFn]
  rfl

theorem local_digest (arr : mem (.localSlot d) = digest z) :
    (Address.slice (field (rootAt d)) 64).load mem = some (.array (encode (List.ofFn z))) := by
  apply digest_slice
  rw [rootAt,Address.load,arr]
  rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcStackedHash
