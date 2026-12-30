module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcFixedBorrows

@[expose] public section
/-!
# Absorb the bounded stack prefix or the complete fallback vector
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcFixedAbsorb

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
open HayateRustUllbcFixedServices
open HayateRustUllbcFixedCalls (raw site calls request response answering)
open HayateRustUllbcFixedSteps (next dst Ran shape called moves)
open HayateRustUllbcEffects (Path Change follow destination)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcFixedVisible (Visible Encoded visible live_value)
open HayateRustUllbcEffects (local_unchanged)
open HayateRustUllbcFixedDrops (Owned result_owned vector_owned)
open HayateRustUllbcHashState (history_iff message_iff update_iff reset_iff effect_iff)
open HayateRustUllbcTableBorrows (reborrow)
open HayateRustUllbcFixedFrame (Frame Captured Ready Start Retry Written ptr view zeros rootAt)
open HayateRustUllbcFixedResponses (replied assigned_result plain enabled Recorded marked Advanced afterMoves)
open HayateRustUllbcFixedBorrows (stack_moves vec_moves fast slow cleared)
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
variable {codec : Codec} {buf : Buffers} {len : Option Nat}
variable {used : Nat} {reply : Reply} {cap : Nat} {xs₀ : List Datum}
variable {changes : List Change} {path : Path} {root : Root} {form : HayateRustUllbc.Field}
variable {n₀ d₀ : Nat} {bytes words : Bytes} {z : Output}
theorem absorbed (sel : Selected i) (here : j = 12 ∨ j = 21)
    (ran : Ran codec eval p orders read env cleanup fuel depth i j mem s r)
    (moved : moves i j mem = some (request i j [ptr 3,view d n],after))
    (three : after (.localSlot 3) = owner .shake [])
    (bytes : (Address.slice (rootAt d) n).load after = some (.array (encode msg)))
    (got : Captured buf msg) :
    r.pc = some (next j) ∧ marked i j buf read r ∧
      r.heap = replace (replace after (.localSlot 3) (owner .shake msg))
        (.localSlot (dst j)) (.tuple []) := by
  let ans := update .shake msg (.tuple [])
  have load : (rootAt 3).load after = some (owner .shake []) := by
    rw [rootAt,Address.load,three]
    rfl
  have used : HayateRustUllbcHashState.eval read after .shake .update [ptr 3,view d n] =
      some ans := update_iff.mpr ⟨[],msg,load,bytes,rfl⟩
  have ok : response codec p read s i j after [ptr 3,view d n] = some (ans,s) := by
    rcases here with rfl|rfl <;> rw [response,used]; all_goals rfl
  have write : effects after [ptr 3,view d n] ans.changes =
      some (replace after (.localSlot 3) (owner .shake msg)) := effect_iff.mpr rfl
  have loc : j ∈ calls := by rcases here with rfl|rfl <;> decide +kernel
  obtain ⟨heap,pos,event⟩ := assigned_result sel loc ran moved ok write
  refine ⟨pos,?_,heap⟩
  have size := HayateRustUllbcHashState.message_length (message_iff.mpr bytes)
  rcases here with rfl|rfl <;> exact ⟨msg,d,got,after,by rw [size]; exact event⟩
theorem from_stack (sel : Selected i) (h : Written base a buf mem (some n) data)
    (fits : n ≤ 2048) (borrow : mem (.localSlot 15) = ptr 3)
    (slice : mem (.localSlot 18) = view 2 n)
    (ran : Ran codec eval p orders read env cleanup fuel depth i 12 mem s r) :
    Advanced base a buf read i 12 r := by
  let m := cleared (fast mem n) 15 16
  have two : m (.localSlot 2) = .array (encode data) := h.two
  have bytes : (Address.slice (rootAt 2) n).load m = some (.array (encode (data.take n))) := by
    simp only [rootAt,Address.load,two,Datum.present,Datum.elements,Option.bind_eq_bind,
      Option.bind_some,encode,List.length_map,h.size,ite_eq_left fits,List.map_take]
  have got := Captured.stack h.got h.size fits
  obtain ⟨pos,mark,heap⟩ := absorbed sel (.inl rfl) ran (stack_moves sel borrow slice)
    h.three bytes got
  refine ⟨?_,mark⟩
  rw [pos,heap]
  exact Frame.fast got rfl h.six

theorem from_vec (sel : Selected i) (got : Captured buf msg)
    (three : mem (.localSlot 3) = owner .shake [])
    (vec : mem (.localSlot 22) = .vector (encode msg))
    (engine : mem (.localSlot 29) = ptr 3)
    (bytes : mem (.localSlot 31) = view 22 msg.length)
    (ran : Ran codec eval p orders read env cleanup fuel depth i 21 mem s r) :
    Advanced base a buf read i 21 r := by
  let m := cleared (slow mem msg.length) 29 30
  have v : m (.localSlot 22) = .vector (encode msg) := vec
  have load : (Address.slice (rootAt 22) msg.length).load m = some (.array (encode msg)) := by
    simp only [rootAt,Address.load,v,Datum.present,Datum.elements,Option.bind_eq_bind,
      Option.bind_some,encode,List.length_map,Nat.le_refl,ite_true,← List.map_take,List.take_length]
  obtain ⟨pos,mark,heap⟩ := absorbed sel (.inr rfl) ran (vec_moves sel engine bytes)
    three load got
  refine ⟨?_,mark⟩
  rw [pos,heap]
  exact Frame.slow got rfl vec
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcFixedAbsorb
