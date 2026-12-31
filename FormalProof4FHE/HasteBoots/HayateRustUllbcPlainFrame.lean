module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcParameterSteps

@[expose] public section
/-!
# Track the ordinary WHIR hash through the stack and vector paths
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPlainFrame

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

abbrev method := plainDigest.id

structure Retry (base : Heap) (a : Address) (mem : Heap) : Prop extends Start base a mem where
  three : mem (.localSlot 3) = owner .shake []

structure Written (base : Heap) (a : Address) (buf : Buffers) (mem : Heap)
    (len : Option Nat) (data : Bytes) : Prop extends Retry base a mem where
  two : mem (.localSlot 2) = .array (encode data)
  four : mem (.localSlot 4) = lengthResult len
  got : buf.stack = some (len,data)
  size : data.length = 2048

inductive Frame (base : Heap) (a : Address) (buf : Buffers) (read : Read) :
    Option Nat → Heap → Prop
  | start {mem : Heap} (h : Start base a mem) : Frame base a buf read (some 0) mem
  | init {mem : Heap} (h : Ready base a mem) : Frame base a buf read (some 2) mem
  | config {mem : Heap} (h : Ready base a mem) (five : mem (.localSlot 5) = .pointer (address push a) none)
      (six : mem (.localSlot 6) = view 2 2048) (nine : mem (.localSlot 9) = standard) :
      Frame base a buf read (some 4) mem
  | branch {mem : Heap} {len : Option Nat} {data : Bytes} (h : Written base a buf mem len data) :
      Frame base a buf read (some 7) mem
  | prefix {mem : Heap} {n : Nat} {data : Bytes} (h : Written base a buf mem (some n) data) :
      Frame base a buf read (some 8) mem
  | error {mem : Heap} {data : Bytes} (h : Written base a buf mem none data) :
      Frame base a buf read (some 9) mem
  | slice {mem : Heap} {data : Bytes} {n : Nat} (h : Written base a buf mem (some n) data)
      (fits : n ≤ 2048) (borrow : mem (.localSlot 13) = ptr 3)
      (bytes : mem (.localSlot 16) = view 2 n) : Frame base a buf read (some 11) mem
  | retry {mem : Heap} {data : Bytes} (h : Retry base a mem) (error : buf.stack = some (none,data)) :
      Frame base a buf read (some 12) mem
  | again {mem : Heap} {data : Bytes} (h : Retry base a mem) (error : buf.stack = some (none,data))
      (input : mem (.localSlot 22) = .pointer (address push a) none)
      (config : mem (.localSlot 23) = standard) : Frame base a buf read (some 15) mem
  | fast {mem : Heap} {msg : Bytes} {n : Nat} (got : Captured buf msg)
      (three : mem (.localSlot 3) = owner .shake msg)
      (four : mem (.localSlot 4) = lengthResult (some n)) :
      Frame base a buf read (some 14) mem
  | unwrap {mem : Heap} {msg : Bytes} (got : Captured buf msg)
      (three : mem (.localSlot 3) = owner .shake [])
      (res : mem (.localSlot 21) = owned msg) : Frame base a buf read (some 17) mem
  | freed {mem : Heap} {msg : Bytes} (got : Captured buf msg)
      (three : mem (.localSlot 3) = owner .shake msg) : Frame base a buf read (some 16) mem
  | vector {mem : Heap} {msg : Bytes} (got : Captured buf msg)
      (three : mem (.localSlot 3) = owner .shake [])
      (vec : mem (.localSlot 20) = .vector (HayateRustUllbcHashState.encode msg)) :
      Frame base a buf read (some 19) mem
  | reset {mem : Heap} {msg : Bytes} (got : Captured buf msg) (three : mem (.localSlot 3) = owner .shake msg) :
      Frame base a buf read (some 18) mem
  | borrow {mem : Heap} {msg : Bytes} (got : Captured buf msg)
      (three : mem (.localSlot 3) = owner .shake [])
      (vec : mem (.localSlot 20) = .vector (HayateRustUllbcHashState.encode msg))
      (engine : mem (.localSlot 27) = ptr 3)
      (bytes : mem (.localSlot 29) = view 20 msg.length) :
      Frame base a buf read (some 22) mem
  | drop {mem : Heap} {msg : Bytes} (got : Captured buf msg)
      (zero : mem (.localSlot 0) = digest (read .shake msg)) :
      Frame base a buf read (some 20) mem
  | slow {mem : Heap} {msg : Bytes} (got : Captured buf msg)
      (three : mem (.localSlot 3) = owner .shake msg)
      (vec : mem (.localSlot 20) = .vector (HayateRustUllbcHashState.encode msg)) :
      Frame base a buf read (some 24) mem
  | released {mem : Heap} {msg : Bytes} (got : Captured buf msg)
      (three : mem (.localSlot 3) = owner .shake msg) : Frame base a buf read (some 25) mem
  | last {mem : Heap} {msg : Bytes} (got : Captured buf msg) (zero : mem (.localSlot 0) = digest (read .shake msg)) :
      Frame base a buf read (some 26) mem
  | done {mem : Heap} {msg : Bytes} (got : Captured buf msg) (zero : mem (.localSlot 0) = digest (read .shake msg)) :
      Frame base a buf read none mem

def Recorded (r : Next S) (j : Nat) (vs : List Datum) (ans : Reply) :=
  ∃ after, r.receipt = some ⟨after,request method j vs,ans⟩

def marked (j : Nat) (buf : Buffers) (read : Read) (r : Next S) : Prop :=
  match j with
  | 0 => Recorded r 0 [] ⟨owner .shake [],[]⟩
  | 11 | 22 => ∃ msg d, Captured buf msg ∧
      Recorded r j [ptr 3,view d msg.length] (update .shake msg (.tuple []))
  | 18 => ∃ msg, Captured buf msg ∧
      Recorded r 18 [ptr 3] (update .shake [] (digest (read .shake msg)))
  | _ => True

def Advanced (base : Heap) (a : Address) (buf : Buffers) (read : Read)
    (j : Nat) (r : Next S) := Frame base a buf read r.pc r.heap ∧ marked j buf read r

def afterMoves (j : Nat) (mem : Heap) := ((moves method j mem).map Prod.snd).getD mem
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPlainFrame
