module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcKeyFrame

@[expose] public section
/-!
# Successful control flow through the context check and slice borrow
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcKeyState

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


open HayateRustUllbcKeyServices (columns shifted_columns)
open HayateRustUllbcKeyFrame
variable {x : Input} {f : Side}

def pathIds : List Nat := [0,2,4,5,6,10,13,16,21,23]
def successor : Nat → Option Nat
  | 0 => some 2
  | 2 => some 4
  | 4 => some 5
  | 5 => some 6
  | 6 => some 10
  | 10 => some 13
  | 13 => some 16
  | 16 => some 21
  | 21 => some 23
  | _ => none

inductive Phase (f : Side) (x : Input) (base mem : Heap) : Option Nat → Prop
  | init (fr : Live x base mem) : Phase f x base mem (some 0)
  | received (fr : Live x base mem) (out : mem (.localSlot 8) = wrapped x.expected) :
      Phase f x base mem (some 2)
  | converted (fr : Live x base mem) (out : mem (.localSlot 7) = mapped f x.expected) :
      Phase f x base mem (some 4)
  | branch (fr : Live x base mem) (out : mem (.localSlot 6) = tested f x.expected) :
      Phase f x base mem (some 5)
  | checked (fr : Live x base mem) (out : mem (.localSlot 6) = tested f x.expected) :
      Phase f x base mem (some 6)
  | decide (fr : Live x base mem) (out : mem (.localSlot 6) = tested f x.expected)
      (neq : mem (.localSlot 3) = .bits (different x).toNat) : Phase f x base mem (some 10)
  | same (fr : Live x base mem) (out : mem (.localSlot 6) = tested f x.expected)
      (eq : x.expected = x.context) : Phase f x base mem (some 13)
  | ready (fr : Live x base mem) (eq : x.expected = x.context) : Phase f x base mem (some 16)
  | slice (arg : mem (.localSlot (f.pick 20 19)) = x.shifted)
      (roots : mem (.localSlot (f.pick 22 21)) = x.span f)
      (eq : x.expected = x.context) : Phase f x base mem (some 21)
  | batched (val : mem (.localSlot (f.pick 19 18)) = x.batch f)
      (eq : x.expected = x.context) : Phase f x base mem (some 23)
  | finished (val : mem (.localSlot 0) = packed f (x.batch f))
      (eq : x.expected = x.context) : Phase f x base mem none

def Advanced (f : Side) (x : Input) (base : Heap) (j : Nat) (r : Next S) :=
  r.pc = successor j ∧ Phase f x base r.heap r.pc

theorem start (f : Side) (x : Input) (base : Heap) :
    Phase f x base (enter (method f) base x.args) (some 0) := by
  cases f <;> exact .init ⟨mirror _ _ _,rfl,rfl⟩

theorem live (state : Phase f x base mem (some j)) : j ∈ pathIds := by
  cases state <;> decide

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcKeyState
