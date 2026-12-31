module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPlainBorrows

@[expose] public section
/-!
# Identify the exact bincode byte prefix consumed by either SHAKE update
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPlainAbsorb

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
open HayateRustUllbcPlainFrame (method Frame Advanced Written Retry afterMoves marked)
open HayateRustUllbcFixedBorrows (cleared)
open HayateRustUllbcPlainBorrows (fast slow stack_moves vec_moves)
open HayateRustUllbcHashState (message_iff)
theorem absorbed (here : j = 11 ∨ j = 22)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method j mem s r)
    (moved : moves method j mem = some (request method j [ptr 3,view d n],after))
    (three : after (.localSlot 3) = owner .shake [])
    (bytes : (Address.slice (rootAt d) n).load after = some (.array (encode msg)))
    (got : Captured buf msg) :
    r.pc = some (next method j) ∧ marked j buf read r ∧
      r.heap = replace (replace after (.localSlot 3) (owner .shake msg))
        (.localSlot (dst method j)) (.tuple []) := by
  let ans := update .shake msg (.tuple [])
  have load : (rootAt 3).load after = some (owner .shake []) := by
    rw [rootAt,Address.load,three]
    rfl
  have used : HayateRustUllbcHashState.eval read after .shake .update [ptr 3,view d n] =
      some ans := update_iff.mpr ⟨[],msg,load,bytes,rfl⟩
  have ok : response codec p read s method j after [ptr 3,view d n] = some (ans,s) := by
    rcases here with rfl|rfl <;>
      change (HayateRustUllbcHashState.eval read after .shake .update [ptr 3,view d n]).map
      (fun x => (x,s)) = _
    all_goals rw [used]; rfl
  have write : effects after [ptr 3,view d n] ans.changes =
      some (replace after (.localSlot 3) (owner .shake msg)) := effect_iff.mpr rfl
  have loc : (method,j) ∈ sites := by rcases here with rfl|rfl <;> decide +kernel
  obtain ⟨heap,pos,event⟩ := assigned_result loc ran moved ok write
  refine ⟨pos,?_,heap⟩
  have size := HayateRustUllbcHashState.message_length (message_iff.mpr bytes)
  rcases here with rfl|rfl <;> exact ⟨msg,d,got,after,by rw [size]; exact event⟩
theorem from_stack (h : Written base a buf mem (some n) data)
    (fits : n ≤ 2048) (borrow : mem (.localSlot 13) = ptr 3)
    (slice : mem (.localSlot 16) = view 2 n)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 11 mem s r) :
    Advanced base a buf read 11 r := by
  let m := cleared (fast mem n) 13 14
  have two : m (.localSlot 2) = .array (encode data) := h.two
  have bytes : (Address.slice (rootAt 2) n).load m = some (.array (encode (data.take n))) := by
    simp only [rootAt,Address.load,two,Datum.present,Datum.elements,Option.bind_eq_bind,
      Option.bind_some,encode,List.length_map,h.size,ite_eq_left fits,List.map_take]
  have got := Captured.stack h.got h.size fits
  obtain ⟨pos,mark,heap⟩ := absorbed (.inl rfl) ran (stack_moves borrow slice)
    h.three bytes got
  refine ⟨?_,mark⟩
  rw [pos,heap]
  exact Frame.fast got rfl h.four

theorem from_vec (got : Captured buf msg)
    (three : mem (.localSlot 3) = owner .shake [])
    (vec : mem (.localSlot 20) = .vector (encode msg))
    (engine : mem (.localSlot 27) = ptr 3)
    (bytes : mem (.localSlot 29) = view 20 msg.length)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 22 mem s r) :
    Advanced base a buf read 22 r := by
  let m := cleared (slow mem msg.length) 27 28
  have v : m (.localSlot 20) = .vector (encode msg) := vec
  have load : (Address.slice (rootAt 20) msg.length).load m = some (.array (encode msg)) := by
    simp only [rootAt,Address.load,v,Datum.present,Datum.elements,Option.bind_eq_bind,
      Option.bind_some,encode,List.length_map,Nat.le_refl,ite_true,← List.map_take,List.take_length]
  obtain ⟨pos,mark,heap⟩ := absorbed (.inr rfl) ran (vec_moves engine bytes)
    three load got
  refine ⟨?_,mark⟩
  rw [pos,heap]
  exact Frame.slow got rfl vec
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPlainAbsorb
