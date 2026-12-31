module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBulkExecution

@[expose] public section
/-!
# Heap facts and call receipts indexed by the observed program counter
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBulkStage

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
open HayateRustUllbcBulkSingle (Pick)
open HayateRustUllbcBulkConfig (Selected)
open HayateRustUllbcBulkReserve (ReadyIter)
open HayateRustUllbcBulkForward (Child)
open HayateRustUllbcBulkExecution (output bytesOf)
open HayateRustUllbcParameterFrame (Recorded)
variable {f : List Scalar → Output}

def route : List Nat := [0,2,3,4,6,8,10,12,14,16,18,19,22,26,30,34,38,42,46,49,50,51,52,54,55,57,58,59,60]

def target (x : Group) (n : Nat) : Nat → Option Nat
  | 0 => some 2
  | 2 => some (if x.rows.length = 1 then 3 else 4)
  | 3 => some 6
  | 4 => some 8
  | 6 => some 10
  | 8 => some 12
  | 10 => none
  | 12 => some 14
  | 14 => some 16
  | 16 => some 18
  | 18 => some 19
  | 19 => some 22
  | 22 => some 26
  | 26 => some 30
  | 30 => some 34
  | 34 => some 38
  | 38 => some 42
  | 42 => some 46
  | 46 => some (if n < x.rows.length then 50 else 49)
  | 49 => some 51
  | 50 => some 52
  | 51 => some 54
  | 52 => some 55
  | 54 => some 57
  | 55 => some 42
  | 57 => some 58
  | 58 => some 59
  | 59 => some 60
  | 60 => none
  | _ => none

def nextIndex (j n : Nat) := if j = 30 then 0 else if j = 55 then n+1 else n

def mode (x : Group) : Option Nat → Prop
  | some 3 | some 6 | some 10 => x.rows.length = 1
  | some 0 | some 2 | none => True
  | _ => x.rows.length ≠ 1

inductive At (x : Group) (cb : Nat) (base : Heap) (read : Read)
    (f : List Scalar → Output) (mem : Heap) (n : Nat) : Option Nat → Prop where
  | start (fr : Frame x base mem) :
      At x cb base read f mem n (some 0)
  | tested (fr : Frame x base mem) (len : mem (.localSlot 5) = .bits x.rows.length) :
      At x cb base read f mem n (some 2)
  | single (fr : Frame x base mem) :
      At x cb base read f mem n (some 3)
  | grouped (fr : Frame x base mem) :
      At x cb base read f mem n (some 4)
  | child (fr : Pick x base mem) :
      At x cb base read f mem n (some 6)
  | iter (fr : Frame x base mem) (it : mem (.localSlot 15) = x.iter 0) :
      At x cb base read f mem n (some 8)
  | fast (dg : mem (.localSlot 0) = digest (output read f x)) :
      At x cb base read f mem n (some 10)
  | map (fr : Frame x base mem) (it : mem (.localSlot 14) = x.iter 0) :
      At x cb base read f mem n (some 12)
  | sum (fr : Frame x base mem) (len : mem (.localSlot 13) = .bits x.total) :
      At x cb base read f mem n (some 14)
  | standard₀ (fr : Frame x base mem) (cfg : mem (.localSlot 19) = standard)
      (len : mem (.localSlot 13) = .bits x.total) :
      At x cb base read f mem n (some 16)
  | config (fr : Frame x base mem) (cfg : mem (.localSlot 18) = fixed)
      (len : mem (.localSlot 13) = .bits x.total) :
      At x cb base read f mem n (some 18)
  | fixed₀ (fr : Selected x cb base mem) :
      At x cb base read f mem n (some 19)
  | header₀ (fr : Header x cb base mem) :
      At x cb base read f mem n (some 22)
  | written (fr : Writing x cb base mem) (res : mem (.localSlot 25) = owned x.tagged) :
      At x cb base read f mem n (some 26)
  | reserved (fr : Writing x cb base mem) (buf : mem (.localSlot 24) = x.vector 0) :
      At x cb base read f mem n (some 30)
  | begin₀ (fr : ReadyIter x cb base mem) (zero : n = 0) :
      At x cb base read f mem n (some 34)
  | first (fr : ReadyIter x cb base mem) (it : mem (.localSlot 41) = x.iter 0) (zero : n = 0) :
      At x cb base read f mem n (some 38)
  | loop (fr : Loop x cb base mem n) :
      At x cb base read f mem n (some 42)
  | test (opt : More x cb base mem n ∨ (n = x.rows.length ∧ Done x mem ∧
      mem (.localSlot 44) = HayateRustUllbcBulkNext.done₀)) :
      At x cb base read f mem n (some 46)
  | end₀ (fr : Done x mem) :
      At x cb base read f mem n (some 49)
  | more (fr : More x cb base mem n) :
      At x cb base read f mem n (some 50)
  | new₀ (vec : mem (.localSlot 24) = .vector (encode (bytesOf x)))
      (h : mem (.localSlot 55) = owner .shake []) (fit : (bytesOf x).length < 2^64) :
      At x cb base read f mem n (some 51)
  | mapped (row : Row) (fr : Mapped x cb base mem n row) :
      At x cb base read f mem n (some 52)
  | absorb (vec : mem (.localSlot 24) = .vector (encode (bytesOf x)))
      (h : mem (.localSlot 55) = owner .shake []) (p : mem (.localSlot 57) = ptr 55)
      (d : mem (.localSlot 59) = view 24 (bytesOf x).length) :
      At x cb base read f mem n (some 54)
  | again (fr : Loop x cb base mem (n+1)) :
      At x cb base read f mem n (some 55)
  | reset (h : mem (.localSlot 55) = owner .shake (bytesOf x)) :
      At x cb base read f mem n (some 57)
  | drop₀ (dg : mem (.localSlot 0) = digest (output read f x)) :
      At x cb base read f mem n (some 58)
  | drop₁ (dg : mem (.localSlot 0) = digest (output read f x)) :
      At x cb base read f mem n (some 59)
  | finish (dg : mem (.localSlot 0) = digest (output read f x)) :
      At x cb base read f mem n (some 60)
  | returned (dg : mem (.localSlot 0) = digest (output read f x)) :
      At x cb base read f mem n none

def Reached (x : Group) (cb : Nat) (base : Heap) (read : Read) (f : List Scalar → Output)
    (mem : Heap) (n : Nat) (pc : Option Nat) :=
  mode x pc ∧ At x cb base read f mem n pc

def marked (x : Group) (read : Read) (r : Next S) : Nat → Prop
  | 49 => Recorded r method 49 [] ⟨owner .shake [],[]⟩
  | 54 => Recorded r method 54 [ptr 55,view 24 (bytesOf x).length]
      (update .shake (bytesOf x) (.tuple []))
  | 57 => Recorded r method 57 [ptr 55]
      (update .shake [] (digest (read .shake (bytesOf x))))
  | _ => True

def Advanced (x : Group) (cb : Nat) (base : Heap) (read : Read)
    (f : List Scalar → Output) (n j : Nat) (r : Next S) : Prop :=
  r.pc = target x n j ∧
  Reached x cb base read f r.heap (nextIndex j n) r.pc ∧ marked x read r j

theorem live (stage : At x cb base read f mem n (some j)) : j ∈ route := by
  cases stage <;> decide

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBulkStage
