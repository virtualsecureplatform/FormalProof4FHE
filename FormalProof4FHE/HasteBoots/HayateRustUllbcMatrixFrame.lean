module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPlainExecution

@[expose] public section
/-!
# Live matrix arguments and the byte vector consumed by SHAKE
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcMatrixFrame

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

abbrev method := matrixDigest.id
def tag := Datum.array (encode (utf8 "HasteBoots matrix-weighted WHIR v1"))
def pair (a : Address) := Datum.tuple [view 21 34,.pointer (address push a) none]

/-- The serializer sees the tuple actually assembled in this frame. -/
def Serializes (codec : Codec) (base : Heap) (a : Address) (msg : Bytes) :=
  ∀ {mem : Heap}, Visible base mem → mem (.localSlot 21) = tag → mem (.localSlot 5) = pair a →
    ∃ buf, codec method mem (rootAt 5) = some buf ∧ buf.vector = some msg

inductive Frame (base : Heap) (a : Address) (msg : Bytes) (read : Read) :
    Option Nat → Heap → Prop
  | start {mem : Heap} (ready : Start base a mem) : Frame base a msg read (some 0) mem
  | label {mem : Heap} (ready : Start base a mem) (t : mem (.localSlot 21) = tag)
      (slice : mem (.localSlot 6) = view 21 34) : Frame base a msg read (some 2) mem
  | input {mem : Heap} (vis : Visible base mem) (t : mem (.localSlot 21) = tag)
      (fields : mem (.localSlot 5) = pair a) (ptr₀ : mem (.localSlot 4) = ptr 5)
      (cfg : mem (.localSlot 10) = standard) : Frame base a msg read (some 4) mem
  | encoded {mem : Heap} (three : mem (.localSlot 3) = owned msg) :
      Frame base a msg read (some 6) mem
  | vector {mem : Heap} (vec : mem (.localSlot 2) = .vector (encode msg)) :
      Frame base a msg read (some 8) mem
  | new {mem : Heap} (vec : mem (.localSlot 2) = .vector (encode msg))
      (h : mem (.localSlot 13) = owner .shake []) : Frame base a msg read (some 10) mem
  | borrow {mem : Heap} (vec : mem (.localSlot 2) = .vector (encode msg))
      (h : mem (.localSlot 13) = owner .shake []) (hash : mem (.localSlot 15) = ptr 13)
      (data : mem (.localSlot 17) = view 2 msg.length) : Frame base a msg read (some 13) mem
  | absorbed {mem : Heap} (h : mem (.localSlot 13) = owner .shake msg) :
      Frame base a msg read (some 15) mem
  | returned {mem : Heap} (zero : mem (.localSlot 0) = digest (read .shake msg)) :
      Frame base a msg read (some 16) mem
  | release {mem : Heap} (zero : mem (.localSlot 0) = digest (read .shake msg)) :
      Frame base a msg read (some 17) mem
  | last {mem : Heap} (zero : mem (.localSlot 0) = digest (read .shake msg)) :
      Frame base a msg read (some 18) mem
  | done {mem : Heap} (zero : mem (.localSlot 0) = digest (read .shake msg)) :
      Frame base a msg read none mem

def Recorded (r : Next S) (j : Nat) (vs : List Datum) (ans : Reply) :=
  ∃ after, r.receipt = some ⟨after,request method j vs,ans⟩

def marked (j : Nat) (msg : Bytes) (read : Read) (r : Next S) : Prop :=
  match j with
  | 8 => Recorded r j [] ⟨owner .shake [],[]⟩
  | 13 => Recorded r j [ptr 13,view 2 msg.length] (update .shake msg (.tuple []))
  | 15 => Recorded r j [ptr 13] (update .shake [] (digest (read .shake msg)))
  | _ => True

def Advanced (base : Heap) (a : Address) (msg : Bytes) (read : Read)
    (j : Nat) (r : Next S) := Frame base a msg read r.pc r.heap ∧ marked j msg read r

def afterMoves (j : Nat) (mem : Heap) := ((moves method j mem).map Prod.snd).getD mem
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcMatrixFrame
