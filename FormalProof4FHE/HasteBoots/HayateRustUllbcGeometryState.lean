module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryFrame

@[expose] public section
/-!
# Control flow of the geometry validator on an accepted run
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryState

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


open HayateRustUllbcGeometryServices (dimensions dims validWidth defined short variablesFor
  ownedArray successDims badWidth enumerated someItem noItem pair)
open HayateRustUllbcGeometryFrame
variable {x : Input}

def route := [0,2,4,6,7,10,14,16,18,19,20,22,24,26,25,27,28,29,30,31,32,33,35,37,38,39,42,44,46,47,48,50]

def successor (n : Nat) : Nat → Option Nat
  | 0 => some 2
  | 2 => some 4
  | 4 => some 6
  | 6 => some 7
  | 7 => some 10
  | 10 => some 14
  | 14 => some 16
  | 16 => some 18
  | 18 => some 19
  | 19 => some 20
  | 20 => some 22
  | 22 => if n < 4 then some 25 else some 24
  | 24 => some 26
  | 26 => none
  | 25 => some 27
  | 27 => if n % 2 = 0 then some 28 else some 29
  | 28 => some 30
  | 29 => some 31
  | 30 => some 32
  | 31 => some 33
  | 32 => some 35
  | 33 => some 37
  | 35 => some 39
  | 37 => some 38
  | 38 => some 32
  | 39 => some 42
  | 42 => some 44
  | 44 => some 46
  | 46 => some 47
  | 47 => some 48
  | 48 => some 50
  | 50 => some 20
  | _ => none

def cursor (n j : Nat) := if j = 50 then n+1 else n

def widthFlag (x : Input) (n : Nat) := if Wide x n then Datum.bits 1 else Datum.bits 0

inductive Phase (x : Input) (base mem : Heap) (n : Nat) : Option Nat → Prop
  | init (fr : Live x base mem) (zero : n = 0) : Phase x base mem n (some 0)
  | width (fr : ReadyFrame x base mem) (zero : n = 0) : Phase x base mem n (some 2)
  | counts (fr : ReadyFrame x base mem) (zero : n = 0) (ok : Regular x)
      (val : mem (.localSlot 7) = successDims x.counts) : Phase x base mem n (some 4)
  | branch (fr : ReadyFrame x base mem) (zero : n = 0) (ok : Regular x)
      (val : mem (.localSlot 6) = tested x) : Phase x base mem n (some 6)
  | tested₀ (fr : ReadyFrame x base mem) (zero : n = 0) (ok : Regular x)
      (val : mem (.localSlot 6) = tested x) : Phase x base mem n (some 7)
  | gather (fr : ReadyFrame x base mem) (zero : n = 0) (ok : Regular x)
      (val : mem (.localSlot 5) = dims x.counts) : Phase x base mem n (some 10)
  | zip (fr : Held x base mem n) (zero : n = 0)
      (val : mem (.localSlot 17) = ownedArray x.refs)
      (counts : mem (.localSlot 5) = dims x.counts) : Phase x base mem n (some 14)
  | number (fr : Held x base mem n) (zero : n = 0)
      (val : mem (.localSlot 16) = ownedArray x.pairs) : Phase x base mem n (some 16)
  | iter (fr : Held x base mem n) (zero : n = 0)
      (val : mem (.localSlot 15) = x.iterator 0) : Phase x base mem n (some 18)
  | start (fr : Held x base mem n) (zero : n = 0)
      (val : mem (.localSlot 14) = x.iterator 0) : Phase x base mem n (some 19)
  | loop (fr : Loop x base mem n) : Phase x base mem n (some 20)
  | more (fr : Active x base mem n)
      (val : mem (.localSlot 25) = slot x n) : Phase x base mem n (some 22)
  | empty
      (val : mem (.localSlot 25) = noItem)
      (stop : n = 4) (all : Valid x) : Phase x base mem n (some 22)
  | drop
      (stop : n = 4) (all : Valid x) : Phase x base mem n (some 24)
  | exit
      (stop : n = 4) (all : Valid x) : Phase x base mem n (some 26)
  | row (fr : Active x base mem n)
      (val : mem (.localSlot 25) = slot x n) : Phase x base mem n (some 25)
  | parity (fr : Point x base mem n)
      (val : mem (.localSlot 35) = .bits n) : Phase x base mem n (some 27)
  | even (fr : Point x base mem n)
      (eq : n % 2 = 0) : Phase x base mem n (some 28)
  | odd (fr : Point x base mem n)
      (ne : n % 2 ≠ 0) : Phase x base mem n (some 29)
  | source (fr : Point x base mem n)
      (val : mem (.localSlot 37) = .bits (x.rows n).width)
      (eq : n % 2 = 0) : Phase x base mem n (some 30)
  | helper (fr : Point x base mem n)
      (val : mem (.localSlot 41) = .bits (x.rows n).width)
      (ne : n % 2 ≠ 0) : Phase x base mem n (some 31)
  | decision (fr : Point x base mem n)
      (val : mem (.localSlot 32) = widthFlag x n) : Phase x base mem n (some 32)
  | upper (fr : Point x base mem n)
      (ne : n % 2 ≠ 0) (positive : 0 < (x.rows n).width) : Phase x base mem n (some 33)
  | vars (fr : Point x base mem n)
      (wide : Wide x n) : Phase x base mem n (some 35)
  | limit (fr : Point x base mem n)
      (val : mem (.localSlot 43) = .bits (x.rows n).width)
      (ne : n % 2 ≠ 0) (positive : 0 < (x.rows n).width) : Phase x base mem n (some 37)
  | pending (fr : Point x base mem n)
      (val : mem (.localSlot 32) = widthFlag x n) : Phase x base mem n (some 38)
  | count (fr : Point x base mem n)
      (val : mem (.localSlot 48) = .bits (x.rows n).vars)
      (wide : Wide x n) : Phase x base mem n (some 39)
  | item (fr : Point x base mem n)
      (valid : Checked x n) : Phase x base mem n (some 42)
  | received (fr : Active x base mem n)
      (val : mem (.localSlot 57) = wrapped (x.rows n).result)
      (valid : Checked x n) : Phase x base mem n (some 44)
  | converted (fr : Active x base mem n)
      (val : mem (.localSlot 56) = mapped (x.rows n).result)
      (valid : Checked x n) : Phase x base mem n (some 46)
  | flow (fr : Active x base mem n)
      (val : mem (.localSlot 55) = branched (x.rows n).result)
      (valid : Checked x n) : Phase x base mem n (some 47)
  | checked (fr : Active x base mem n)
      (val : mem (.localSlot 55) = branched (x.rows n).result)
      (valid : Checked x n) : Phase x base mem n (some 48)
  | back (fr : Loop x base mem (n+1))
      (valid : Checked x n) : Phase x base mem n (some 50)
  | done
      (val : mem (.localSlot 0) = result)
      (all : Valid x) : Phase x base mem n none

def Advanced (x : Input) (base : Heap) (n j : Nat) (r : Next S) :=
  r.pc = successor n j ∧ Phase x base r.heap (cursor n j) r.pc

theorem live (fr : Phase x base mem n (some j)) : j ∈ route := by
  cases fr <;> decide

theorem start (x : Input) (base : Heap) :
    Phase x base (enter method base x.args) 0 (some 0) :=
  .init (initial _ _) rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryState
