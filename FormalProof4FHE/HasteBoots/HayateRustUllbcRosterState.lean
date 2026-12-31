module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRosterFrame

@[expose] public section
/-!
# Range, branch and vector invariant for the three context builders
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRosterState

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

open HayateRustUllbcRosterFrame
variable {f : Kind} {x : Batch} {e : Entry}

def route := [0,2,4,6,9,10,11,12,14,15,16,19,21]

def successor (x : Batch) (n : Nat) : Nat → Option Nat
  | 0 => some 2 | 2 => some 4 | 4 => some 6 | 6 => some 9 | 9 => some 10
  | 10 => if n < x.rows.length then some 12 else some 11
  | 12 => some 14 | 14 => some 15 | 15 => some 16 | 16 => some 19
  | 19 => some 21 | 21 => some 9 | _ => none

def cursor (n j : Nat) := if j = 21 then n+1 else n

structure Pending (f : Kind) (x : Batch) (base mem : Heap) (n : Nat) (e : Entry) : Prop
    extends Active f x base mem n e where
  pointer : mem (.localSlot 12) = x.ref n
  dst : mem (.localSlot 14) = ptr 2

def Source (x : Batch) (mem : Heap) :=
  mem (.localSlot 1) = .pointer x.target (some x.rows.length)

inductive Phase (f : Kind) (x : Batch) (base mem : Heap) (n : Nat) : Option Nat → Prop
  | init (im : Mirror base mem) (src : Source x mem) (zero : n = 0) : Phase f x base mem n (some 0)
  | measured (im : Mirror base mem) (src : Source x mem) (zero : n = 0)
      (count : mem (.localSlot 3) = .bits x.rows.length) : Phase f x base mem n (some 2)
  | allocated (im : Mirror base mem) (src : Source x mem) (zero : n = 0)
      (empty : mem (.localSlot 2) = .vector []) : Phase f x base mem n (some 4)
  | range (im : Mirror base mem) (zero : n = 0) (empty : mem (.localSlot 2) = .vector [])
      (iter : mem (.localSlot 5) = x.iterator 0) : Phase f x base mem n (some 6)
  | loop (fr : Loop f x base mem n) : Phase f x base mem n (some 9)
  | someIndex {e : Entry} (fr : Active f x base mem n e)
      (index : mem (.localSlot 8) = yielded f x n) : Phase f x base mem n (some 10)
  | noIndex (seen : mem (.localSlot 2) = .vector (prefixOf f x n))
      (index : mem (.localSlot 8) = exhausted f) (final : n = x.rows.length) :
      Phase f x base mem n (some 10)
  | returning (seen : mem (.localSlot 2) = .vector (prefixOf f x n))
      (final : n = x.rows.length) : Phase f x base mem n (some 11)
  | chosen {e : Entry} (fr : Active f x base mem n e)
      (index : mem (.localSlot 8) = yielded f x n) : Phase f x base mem n (some 12)
  | received {e : Entry} (fr : Pending f x base mem n e)
      (ret : mem (.localSlot (resultSlot f)) = answerOf f e.result) : Phase f x base mem n (some 14)
  | branch {e : Entry} (fr : Pending f x base mem n e)
      (val : mem (.localSlot (flowSlot f)) = tested f e.result) : Phase f x base mem n (some 15)
  | checked {e : Entry} (fr : Pending f x base mem n e)
      (val : mem (.localSlot (flowSlot f)) = tested f e.result) : Phase f x base mem n (some 16)
  | pushed {e : Entry} (fr : Loop f x base mem (n+1))
      (val : mem (.localSlot (flowSlot f)) = tested f e.result) : Phase f x base mem n (some 19)
  | clean (fr : Loop f x base mem (n+1)) : Phase f x base mem n (some 21)
  | done (out : mem (.localSlot 0) = output f x) : Phase f x base mem n none

def Advanced (f : Kind) (x : Batch) (base : Heap) (n j : Nat) (r : Next S) :=
  r.pc = successor x n j ∧ Phase f x base r.heap (cursor n j) r.pc

def movedHeap (f : Kind) (j : Nat) (mem : Heap) :=
  ((moves (method f) j mem).map Prod.snd).getD mem

theorem first (f : Kind) (x : Batch) (base : Heap) :
    Phase f x base (enter (method f) base x.args) 0 (some 0) := by
  cases f <;> exact .init (mirror _ _ _) rfl rfl

theorem live (start : Phase f x base mem n (some j)) : j ∈ route := by
  cases start <;> decide

theorem status (current : Phase f x base mem n (some 9)) : n ≤ x.rows.length := by
  cases current with
  | loop fr => exact fr.le

theorem here (current : Phase f x base mem n (some 12)) :
    ∃ e, Active f x base mem n e ∧ mem (.localSlot 8) = yielded f x n := by
  cases current with
  | chosen fr index => exact ⟨_,fr,index⟩

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRosterState
