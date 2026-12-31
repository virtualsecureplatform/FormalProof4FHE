module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcMatrixVector

@[expose] public section
/-!
# Absorb the complete matrix vector and return the SHAKE reader output
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcMatrixHash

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
open HayateRustUllbcMatrixFrame (method Frame Serializes tag pair Advanced afterMoves marked)

open HayateRustUllbcFixedBorrows (sliceRef cleared)

def borrowed (mem : Heap) (n : Nat) := edit mem [(16,view 2 n),(18,.vacant)]

theorem prepare_view (got : mem (.localSlot 17) = view 2 n) :
    (raw method 13).body.foldlM step mem = some (borrowed mem n) := by
  have f : step mem (sliceRef 16 6535 17 6536) =
      some (replace mem (.localSlot 16) (view 2 n)) := reborrow got
  change (step mem (sliceRef 16 6535 17 6536)).bind _ = _
  rw [f]
  rfl

theorem absorb (vec : mem (.localSlot 2) = .vector (encode msg))
    (h : mem (.localSlot 13) = owner .shake []) (hash : mem (.localSlot 15) = ptr 13)
    (data : mem (.localSlot 17) = view 2 msg.length)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 13 mem s r) :
    Advanced base a msg read 13 r := by
  let m := cleared (borrowed mem msg.length) 15 16
  let vs := [ptr 13,view 2 msg.length]
  have moved : moves method 13 mem = some (request method 13 vs,m) := by
    rw [moves,prepare_view data,Option.bind_eq_bind,Option.bind_some]
    dsimp only [m]
    rw [← overwrite hash]
    rfl
  have load : (rootAt 13).load m = some (owner .shake []) := by
    rw [rootAt,Address.load,show m (.localSlot 13) = _ from h]
    rfl
  have bytes : (Address.slice (rootAt 2) msg.length).load m = some (.array (encode msg)) := by
    have v : m (.localSlot 2) = .vector (encode msg) := vec
    simp only [rootAt,Address.load,v,Datum.present,Datum.elements,Option.bind_eq_bind,
      Option.bind_some,encode,List.length_map,Nat.le_refl,ite_true,← List.map_take,List.take_length]
  let ans := update .shake msg (.tuple [])
  have used : HayateRustUllbcHashState.eval read m .shake .update vs =
      some ans := update_iff.mpr ⟨[],msg,load,bytes,rfl⟩
  have ok : response codec p read s method 13 m vs = some (ans,s) := by
    change (HayateRustUllbcHashState.eval read m .shake .update vs).map (fun x => (x,s)) = _
    rw [used]
    rfl
  have write : effects m vs ans.changes =
      some (replace m (.localSlot 13) (owner .shake msg)) := effect_iff.mpr rfl
  obtain ⟨heap,pos,event⟩ := assigned_result (by decide +kernel) ran moved ok write
  refine ⟨?_,⟨m,event⟩⟩
  rw [pos,heap]
  exact Frame.absorbed rfl

theorem reset
    (receiver : mem (.localSlot 13) = owner .shake msg)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 15 mem s r) :
    Advanced base a msg read 15 r := by
  let m := afterMoves 15 mem
  have moved : moves method 15 mem = some (request method 15 [ptr 13],m) := rfl
  let ans := update .shake [] (digest (read .shake msg))
  have load : (rootAt 13).load m = some (owner .shake msg) := by
    rw [rootAt,Address.load,show m (.localSlot 13) = _ from receiver]
    rfl
  have result : HayateRustUllbcHashState.eval read m .shake .reset [ptr 13] = some ans :=
    reset_iff.mpr ⟨msg,load,rfl⟩
  have ok : response codec p read s method 15 m [ptr 13] = some (ans,s) := by
    change (HayateRustUllbcHashState.eval read m .shake .reset [ptr 13]).map (fun x => (x,s)) = _
    rw [result]
    rfl
  have write : effects m [ptr 13] ans.changes =
      some (replace m (.localSlot 13) (owner .shake [])) := effect_iff.mpr rfl
  obtain ⟨heap,pos,event⟩ := assigned_result (by decide +kernel) ran moved ok write
  refine ⟨?_,⟨m,event⟩⟩
  rw [pos,heap]
  exact Frame.returned rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcMatrixHash
