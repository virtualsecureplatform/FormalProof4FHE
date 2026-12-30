module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcFixedDrops

@[expose] public section
/-!
# Live values of the fixed-width Rust serializer
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcFixedFrame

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
def rootAt (d : Nat) := Address.root (.localSlot d)
def ptr (d : Nat) := Datum.pointer (rootAt d) none
def view (d n : Nat) := Datum.pointer (rootAt d) (some n)

def zeros := Datum.array (List.replicate 2048 (.bits 0))

/-- The exact bytes used on the successful path. If the stack
    encoder returned an error its partial output is never absorbed. -/
inductive Captured (buf : Buffers) : Bytes → Prop
  | stack {n : Nat} {data : Bytes}
      (got : buf.stack = some (some n,data)) (size : data.length = 2048)
      (fits : n ≤ 2048) : Captured buf (data.take n)
  | vector {data msg : Bytes}
      (error : buf.stack = some (none,data)) (got : buf.vector = some msg) :
      Captured buf msg

theorem Captured.unique (h : Captured buf msg) (k : Captured buf data) : msg = data := by
  cases h <;> cases k <;> simp_all

structure Start (base : Heap) (a : Address) (mem : Heap) : Prop where
  vis : Visible base mem
  one : mem (.localSlot 1) = .pointer (address push a) none

structure Ready (base : Heap) (a : Address) (mem : Heap) : Prop extends Start base a mem where
  two : mem (.localSlot 2) = zeros
  three : mem (.localSlot 3) = owner .shake []

structure Retry (base : Heap) (a : Address) (mem : Heap) : Prop extends Start base a mem where
  three : mem (.localSlot 3) = owner .shake []
  four : mem (.localSlot 4) = fixed

structure Written (base : Heap) (a : Address) (buf : Buffers) (mem : Heap)
    (len : Option Nat) (data : Bytes) : Prop extends Retry base a mem where
  two : mem (.localSlot 2) = .array (encode data)
  six : mem (.localSlot 6) = lengthResult len
  got : buf.stack = some (len,data)
  size : data.length = 2048
/-- Live slots on entry to each normal block. These assertions need
    no assignment to the result slot until the call to output_reset. -/
inductive Frame (base : Heap) (a : Address) (buf : Buffers) (read : Read) :
    Option Nat → Heap → Prop
  | start {mem : Heap} (h : Start base a mem) : Frame base a buf read (some 0) mem
  | init {mem : Heap} (h : Ready base a mem) : Frame base a buf read (some 2) mem
  | config {mem : Heap} (h : Ready base a mem) (five : mem (.localSlot 5) = standard) :
      Frame base a buf read (some 4) mem
  | encode {mem : Heap} (h : Ready base a mem) (four : mem (.localSlot 4) = fixed) :
      Frame base a buf read (some 7) mem
  | branch {mem : Heap} {len : Option Nat} {data : Bytes} (h : Written base a buf mem len data) :
      Frame base a buf read (some 8) mem
  | prefix {mem : Heap} {n : Nat} {data : Bytes} (h : Written base a buf mem (some n) data) :
      Frame base a buf read (some 9) mem
  | error {mem : Heap} {data : Bytes} (h : Written base a buf mem none data) :
      Frame base a buf read (some 10) mem
  | slice {mem : Heap} {data : Bytes} {n : Nat} (h : Written base a buf mem (some n) data)
      (fits : n ≤ 2048) (borrow : mem (.localSlot 15) = ptr 3)
      (bytes : mem (.localSlot 18) = view 2 n) : Frame base a buf read (some 12) mem
  | retry {mem : Heap} {data : Bytes} (h : Retry base a mem) (error : buf.stack = some (none,data)) :
      Frame base a buf read (some 13) mem
  | fast {mem : Heap} {msg : Bytes} {n : Nat} (got : Captured buf msg)
      (three : mem (.localSlot 3) = owner .shake msg)
      (six : mem (.localSlot 6) = lengthResult (some n)) :
      Frame base a buf read (some 15) mem
  | unwrap {mem : Heap} {msg : Bytes} (got : Captured buf msg)
      (three : mem (.localSlot 3) = owner .shake [])
      (res : mem (.localSlot 23) = owned msg) : Frame base a buf read (some 16) mem
  | freed {mem : Heap} {msg : Bytes} (got : Captured buf msg)
      (three : mem (.localSlot 3) = owner .shake msg) : Frame base a buf read (some 17) mem
  | vector {mem : Heap} {msg : Bytes} (got : Captured buf msg)
      (three : mem (.localSlot 3) = owner .shake [])
      (vec : mem (.localSlot 22) = .vector (HayateRustUllbcHashState.encode msg)) :
      Frame base a buf read (some 18) mem
  | reset {mem : Heap} {msg : Bytes} (got : Captured buf msg) (three : mem (.localSlot 3) = owner .shake msg) :
      Frame base a buf read (some 19) mem
  | borrow {mem : Heap} {msg : Bytes} (got : Captured buf msg)
      (three : mem (.localSlot 3) = owner .shake [])
      (vec : mem (.localSlot 22) = .vector (HayateRustUllbcHashState.encode msg))
      (engine : mem (.localSlot 29) = ptr 3)
      (bytes : mem (.localSlot 31) = view 22 msg.length) :
      Frame base a buf read (some 21) mem
  | drop {mem : Heap} {msg : Bytes} (got : Captured buf msg)
      (zero : mem (.localSlot 0) = digest (read .shake msg)) :
      Frame base a buf read (some 22) mem
  | slow {mem : Heap} {msg : Bytes} (got : Captured buf msg)
      (three : mem (.localSlot 3) = owner .shake msg)
      (vec : mem (.localSlot 22) = .vector (HayateRustUllbcHashState.encode msg)) :
      Frame base a buf read (some 24) mem
  | released {mem : Heap} {msg : Bytes} (got : Captured buf msg)
      (three : mem (.localSlot 3) = owner .shake msg) : Frame base a buf read (some 25) mem
  | last {mem : Heap} {msg : Bytes} (got : Captured buf msg) (zero : mem (.localSlot 0) = digest (read .shake msg)) :
      Frame base a buf read (some 26) mem
  | done {mem : Heap} {msg : Bytes} (got : Captured buf msg) (zero : mem (.localSlot 0) = digest (read .shake msg)) :
      Frame base a buf read none mem
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcFixedFrame
