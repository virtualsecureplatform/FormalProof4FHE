module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUsedFrame

@[expose] public section
/-!
# Control-flow invariant for match, push and skipped source paths
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUsedState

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
variable {idx : Nat} {expected dg : Output}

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


open HayateRustUllbcRosterFrame (Entry Batch answerOf)
open HayateRustUllbcUsedServices (canonical)

open HayateRustUllbcUsedModel
variable {f : Backend} {x : Data} {e : Entry} {use : Bool} {js : List Nat}
    {as₀ bs : List Nat} {prior : Output}

open HayateRustUllbcUsedFrame
open HayateRustUllbcUsedProperties (lookup_valid checked_valid skip more fresh found)
open HayateRustUllbcUsedServices (scan nextRow)
local notation "pick" => HayateRustUllbcUsedServices.index
variable {m : Nat}

def route := [0,2,4,7,8,9,10,11,12,14,15,17,18,19,21,23,25,26,28,31,32,34,35,
  38,39,41,42,43,44,45,46,47,48,49,50,51]

def successor (x : Data) (n : Nat) : Nat → Option Nat
  | 0 => some 2
  | 2 => some 4
  | 4 => some 7
  | 7 => some 8
  | 8 => some 9
  | 9 => some 10
  | 10 => if n < x.size then some 12 else some 11
  | 11 => some 14
  | 12 => some 15
  | 14 => some 17
  | 15 => if x.used[n]? = some true then some 18 else some 19
  | 17 => none
  | 18 => some 21
  | 19 => some 9
  | 21 => some 23
  | 23 => some 25
  | 25 => some 26
  | 26 => some 28
  | 28 => if x.anchor n = none then some 32 else some 31
  | 31 => some 34
  | 32 => some 35
  | 34 => some 38
  | 35 => some 39
  | 38 => some 35
  | 39 => some 41
  | 41 => if x.previous n = none then some 43 else some 42
  | 42 => some 44
  | 43 => some 45
  | 44 => some 46
  | 45 => some 47
  | 46 => some 48
  | 47 => some 9
  | 48 => some 49
  | 49 => some 50
  | 50 => some 51
  | 51 => some 47
  | _ => none

def cursor (n j : Nat) := if j = 19 ∨ j = 47 then n+1 else n

inductive Phase (f : Backend) (x : Data) (base mem : Heap) (n : Nat) : Option Nat → Prop
  | init (fr : Live x base mem) (zero : n = 0) : Phase f x base mem n (some 0)
  | empty (fr : Live x base mem) (zero : n = 0) (vec : mem (.localSlot 4) = bits []) : Phase f x base mem n (some 2)
  | slice (fr : Carry x base mem n) (val : mem (.localSlot 8) = x.columns.iterator 0)
      (zero : n = 0) : Phase f x base mem n (some 4)
  | number (fr : Carry x base mem n) (val : mem (.localSlot 7) = x.columns.iterator 0)
      (zero : n = 0) : Phase f x base mem n (some 7)
  | iter (fr : Carry x base mem n) (val : mem (.localSlot 6) = x.columns.iterator 0)
      (zero : n = 0) : Phase f x base mem n (some 8)
  | loop (fr : Loop x base mem n) : Phase f x base mem n (some 9)
  | more {e : Entry} (fr : Active x base mem n e) (val : mem (.localSlot 11) = yielded f x n) : Phase f x base mem n (some 10)
  | stop (fr : Carry x base mem n) (val : mem (.localSlot 11) = exhausted f) (last : n = x.size) : Phase f x base mem n (some 10)
  | len (fr : Carry x base mem n) (last : n = x.size) : Phase f x base mem n (some 11)
  | test (fr : Carry x base mem n) (val : mem (.localSlot 71) = .bits (x.reps n).length)
      (last : n = x.size) : Phase f x base mem n (some 14)
  | exit (fr : Carry x base mem n) (last : n = x.size) (all : Valid x) : Phase f x base mem n (some 17)
  | row {e : Entry} (fr : Active x base mem n e) (val : mem (.localSlot 11) = yielded f x n) : Phase f x base mem n (some 12)
  | mask {e : Entry} (fr : Focus x base mem n e) (val : mem (.localSlot 18) = .bits n)
      (lt : n < x.used.length) : Phase f x base mem n (some 15)
  | unused (fr : Loop x base mem (n+1)) (ok : Checked x n) : Phase f x base mem n (some 19)
  | item {e : Entry} (fr : Chosen x base mem n e) : Phase f x base mem n (some 18)
  | received {e : Entry} (fr : Chosen x base mem n e)
      (val : mem (.localSlot 24) = answerOf (kind f) e.result) : Phase f x base mem n (some 21)
  | mapped₁ {e : Entry} (fr : Chosen x base mem n e)
      (val : mem (.localSlot 23) = mapped e.result) : Phase f x base mem n (some 23)
  | branch {e : Entry} (fr : Chosen x base mem n e)
      (val : mem (.localSlot 22) = branched e.result) : Phase f x base mem n (some 25)
  | checked {e : Entry} (fr : Chosen x base mem n e)
      (val : mem (.localSlot 22) = branched e.result) : Phase f x base mem n (some 26)
  | compare {e : Entry} (fr : Current x base mem n e) : Phase f x base mem n (some 28)
  | first {e : Entry} (fr : Current x base mem n e) (miss : x.anchor n = none) : Phase f x base mem n (some 32)
  | prior {e : Entry} {z : Output} (fr : Current x base mem n e) (hit : x.anchor n = some z) : Phase f x base mem n (some 31)
  | different {e : Entry} {z : Output} (fr : Current x base mem n e)
      (val : mem (.localSlot 32) = bit (HayateRustUllbcRootCompare.different z e.result))
      (hit : x.anchor n = some z) : Phase f x base mem n (some 34)
  | same {e : Entry} (fr : Searching x base mem n e) : Phase f x base mem n (some 38)
  | search {e : Entry} (fr : Searching x base mem n e) : Phase f x base mem n (some 35)
  | call {e : Entry} (fr : Searching x base mem n e)
      (val : mem (.localSlot 43) = view 4 (x.reps n).length)
      (ptr₀ : mem (.localSlot 41) = .pointer x.columns.target (some x.size)) : Phase f x base mem n (some 39)
  | decide {e : Entry} (fr : Searching x base mem n e)
      (val : mem (.localSlot 40) = pick (x.previous n)) : Phase f x base mem n (some 41)
  | push {e : Entry} (fr : Searching x base mem n e) (miss : x.previous n = none) : Phase f x base mem n (some 43)
  | pushed (fr : Loop x base mem (n+1)) (ok : Checked x n) : Phase f x base mem n (some 45)
  | alias {e : Entry} {m : Nat} (fr : Alias x base mem n e m)
      (val : mem (.localSlot 40) = pick (some m)) : Phase f x base mem n (some 42)
  | left {e : Entry} {m : Nat} (fr : Alias x base mem n e m)
      (val : mem (.localSlot 54) = .bits m) (lt : m < x.rows.length) : Phase f x base mem n (some 44)
  | right {e : Entry} {m : Nat} {as₀ : List Nat} (fr : Alias x base mem n e m)
      (val : mem (.localSlot 51) = .pointer (x.component m) (some as₀.length))
      (lhs : x.rows[m]? = some as₀) : Phase f x base mem n (some 46)
  | thisRow {e : Entry} {m : Nat} {as₀ : List Nat} (fr : Alias x base mem n e m)
      (val : mem (.localSlot 61) = .bits n) (lhs : x.rows[m]? = some as₀)
      (lt : n < x.rows.length)
      (old : mem (.localSlot 50) = .pointer (x.component m) (some as₀.length)) : Phase f x base mem n (some 48)
  | equal {e : Entry} {m : Nat} {as₀ bs : List Nat} (fr : Alias x base mem n e m)
      (val : mem (.localSlot 58) = .pointer (x.component n) (some bs.length))
      (lhs : x.rows[m]? = some as₀) (rhs : x.rows[n]? = some bs)
      (old : mem (.localSlot 50) = .pointer (x.component m) (some as₀.length)) : Phase f x base mem n (some 49)
  | answer {e : Entry} {m : Nat} {as₀ bs : List Nat} (fr : Alias x base mem n e m)
      (val : mem (.localSlot 49) = bit (decide (as₀.map canonical = bs.map canonical)))
      (lhs : x.rows[m]? = some as₀) (rhs : x.rows[n]? = some bs) : Phase f x base mem n (some 50)
  | good (fr : Loop x base mem (n+1)) (ok : Checked x n) : Phase f x base mem n (some 51)
  | back (fr : Loop x base mem (n+1)) (ok : Checked x n) : Phase f x base mem n (some 47)
  | done (val : mem (.localSlot 0) = packed x.indices) (all : Valid x) : Phase f x base mem n none

def Advanced (f : Backend) (x : Data) (base : Heap) (n j : Nat) (r : Next S) :=
  r.pc = successor x n j ∧ Phase f x base r.heap (cursor n j) r.pc

theorem live (fr : Phase f x base mem n (some j)) : j ∈ route := by
  cases fr <;> decide

theorem start (f : Backend) (x : Data) (base : Heap) :
    Phase f x base (enter (method f) base x.args) 0 (some 0) :=
  .init (initial _ _ _) rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUsedState
