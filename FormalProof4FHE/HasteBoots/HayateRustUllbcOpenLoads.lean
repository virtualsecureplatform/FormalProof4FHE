module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcOpenFrame

@[expose] public section
/-!
# Preserve submitted blocks, indices and auxiliary digests across reborrows
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcOpenLoads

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
open HayateRustUllbcOpenFrame
variable {x : Packet} {f : Nat → List Datum → Output}

theorem content_owned (ok : Stored x base) : Owned x.content := by
  apply Owned.data
  intro obj h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · apply Owned.vector
    intro val mem
    obtain ⟨row,h,rfl⟩ := List.mem_map.mp mem
    exact .vector (ok.localData row h)
  exact path_owned _

theorem loaded (ok : Stored x base) (im : Mirror base mem) :
    (address push x.submission).load mem = some x.option := by
  rw [im.load,ok.sent,Option.map_some,owned_value]
  apply Owned.data
  intro v hv
  split at hv
  · rw [List.mem_singleton] at hv
    subst v
    exact content_owned ok
  contradiction

theorem open_load (ok : Stored x base) (im : Mirror base mem) (yes : x.sent = true) :
    x.opened.load mem = some x.content := by
  change (Address.field (address push x.submission) (.adt 95 (some 1)) 0).load mem = _
  rw [Address.load,loaded ok im,Packet.option,yes]
  rfl

theorem blocks_load (ok : Stored x base) (im : Mirror base mem) (yes : x.sent = true) :
    x.blocks.load mem = some (.vector (x.rows.map Datum.vector)) := by
  rw [Packet.blocks,Address.load,open_load ok im yes]
  rfl

theorem row_load (ok : Stored x base) (im : Mirror base mem) (yes : x.sent = true)
    (at₀ : x.rows[n]? = some row) :
    (x.atRow n).load mem = some (.vector row) := by
  rw [Packet.atRow,Address.load,blocks_load ok im yes]
  change (do let v ← (x.rows.map Datum.vector)[n]?; v.present) = _
  rw [List.getElem?_map,at₀]
  rfl

theorem row_slice (ok : Stored x base) (im : Mirror base mem) (yes : x.sent = true)
    (at₀ : x.rows[n]? = some row) :
    (Address.slice (x.atRow n) row.length).load mem = some (.array row) := by
  rw [Address.load,row_load ok im yes at₀]
  simp [Datum.elements]

theorem words_load (ok : Stored x base) (im : Mirror base mem) :
    x.words.load mem = some (.array (x.ids.map Datum.bits)) := by
  change (address push (.slice x.indices x.ids.length)).load mem = _
  rw [im.load,ok.ids,Option.map_some,value,map_eq,List.map_map]
  rfl

theorem key_load (ok : Stored x base) (im : Mirror base mem) (key : x.ids[n]? = some idx) :
    (Address.element x.words n).load mem = some (.bits idx) := by
  rw [Address.load,words_load ok im]
  change (do let v ← (x.ids.map Datum.bits)[n]?; v.present) = _
  rw [List.getElem?_map,key]
  rfl

theorem path_data (ok : Stored x base) (im : Mirror base mem) (yes : x.sent = true)
    (leaves : mem (.localSlot 18) = buffer ds) (count : ds.length = x.ids.length) :
    HayateRustUllbcPathData.Valid (x.tree ds) mem := by
  refine ⟨⟨ok.height,ok.length,?_,ok.slots,words_load ok im⟩,?_,?_,rfl,?_,ok.proof⟩
  · change ds.length < 2^64
    rw [count]
    exact ok.length
  · change (address push x.commitment).load mem = _
    rw [im.load,ok.root,Option.map_some,relocated]
    rfl
  · change (Address.slice (.root (.localSlot 18)) ds.length).load mem =
      some (.array (ds.map digest))
    rw [Address.load,Address.load,leaves]
    simp [buffer,Datum.present,Datum.elements]
  change x.proof.load mem = some (path x.aux)
  rw [Packet.proof,Address.load,open_load ok im yes]
  rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcOpenLoads
