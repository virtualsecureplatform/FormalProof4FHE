module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcOpenSuccess

@[expose] public section
/-!
# Track opening borrows, the checked prefix and the authenticated leaf sequence
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcOpenStage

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
open HayateRustUllbcOpenFrame
variable {x : Packet} {f : Nat → Output}

def route := [0,1,4,6,8,11,13,14,16,19,20,21,22,23,24,26,28,29,31,32,34,35,36,38,39]

def target (x : Packet) (n : Nat) : Nat → Option Nat
  | 0 => some 1
  | 1 => some 4
  | 4 => some 6
  | 6 => some 8
  | 8 => some 11
  | 11 => some 13
  | 13 => some 14
  | 14 => some 16
  | 16 => some (if n < x.ids.length then 19 else 20)
  | 19 => some 21
  | 20 => some 22
  | 21 => some 23
  | 22 => some 24
  | 23 => some 26
  | 24 => some 28
  | 26 => some 29
  | 28 => some 31
  | 29 => some 32
  | 31 => some 34
  | 32 => some 35
  | 34 => some 36
  | 35 => some 38
  | 36 => some 39
  | 38 => some 14
  | _ => none

def nextIndex (j n : Nat) := if j = 38 then n+1 else n

def leaves (f : Nat → Output) (n : Nat) := (List.range n).map f

theorem length (f : Nat → Output) (n : Nat) : (leaves f n).length = n := by
  simp [leaves]

theorem append (f : Nat → Output) (n : Nat) :
    leaves f (n+1) = leaves f n ++ [f n] := by
  rw [leaves,List.range_succ,List.map_append]; rfl

structure Prefix (x : Packet) (n : Nat) : Prop where
  sent : x.sent = true
  count : x.rows.length = x.ids.length
  le : n ≤ x.ids.length
  checked : ∀ m < n, ∃ row, x.rows[m]? = some row ∧ row.length = x.width

theorem Prefix.extend (pre : Prefix x n) (live : n < x.ids.length)
    (hit : x.rows[n]? = some row) (valid : row.length = x.width) :
    Prefix x (n+1) := by
  refine ⟨pre.sent,pre.count,live,?_⟩
  intro m lt
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with gt|rfl
  · exact pre.checked m gt
  exact ⟨row,hit,valid⟩

def Pre (x : Packet) (n : Nat) : Option Nat → Prop
  | some 0 | some 1 | some 4 | some 6 => n = 0
  | some 8 | some 11 | some 13 => Prefix x n ∧ n = 0
  | _ => Prefix x n

open HayateRustUllbcOpenView (ReadyPath)
open HayateRustUllbcOpenLane (Checked ReadyLeaf)
open HayateRustUllbcOpenLeaf (Hashed)
open HayateRustUllbcOpenVote (Authenticated)

inductive At (lib : Imports S) (cleanup : Dispose) (fuel : Nat) (x : Packet)
    (base : Heap) (f : Nat → Output) (mem : Heap) (n : Nat) : Option Nat → Prop where
  | initial (fr : Initial x base mem) :
      At lib cleanup fuel x base f mem n (some 0)
  | sent (fr : Initial x base mem) (yes : x.sent = true) :
      At lib cleanup fuel x base f mem n (some 1)
  | rows (fr : Frame x base mem) (num : mem (.localSlot 13) = .bits x.rows.length) :
      At lib cleanup fuel x base f mem n (some 4)
  | sizes (fr : Frame x base mem) (num : mem (.localSlot 13) = .bits x.rows.length)
      (ids : mem (.localSlot 15) = .bits x.ids.length) :
      At lib cleanup fuel x base f mem n (some 6)
  | matched (fr : Frame x base mem) :
      At lib cleanup fuel x base f mem n (some 8)
  | reserve (fr : Frame x base mem) (num : mem (.localSlot 19) = .bits x.ids.length) :
      At lib cleanup fuel x base f mem n (some 11)
  | empty (fr : Frame x base mem) (v : mem (.localSlot 18) = .vector []) :
      At lib cleanup fuel x base f mem n (some 13)
  | loop (fr : Cursor x base mem n (leaves f n)) :
      At lib cleanup fuel x base f mem n (some 14)
  | test (fr : Cursor x base mem n (leaves f n)) (lhs : mem (.localSlot 23) = .bits n)
      (rhs : mem (.localSlot 24) = .bits x.ids.length) :
      At lib cleanup fuel x base f mem n (some 16)
  | more (fr : Cursor x base mem n (leaves f n)) (live : n < x.ids.length) :
      At lib cleanup fuel x base f mem n (some 19)
  | stop (fr : Cursor x base mem n (leaves f n)) (done : n = x.ids.length) :
      At lib cleanup fuel x base f mem n (some 20)
  | picked (fr : Cursor x base mem n (leaves f n)) (live : n < x.ids.length)
      (slot : mem (.localSlot 27) = .pointer (x.atRow n) none) :
      At lib cleanup fuel x base f mem n (some 21)
  | exit₀ (fr : Cursor x base mem n (leaves f n)) (done : n = x.ids.length) :
      At lib cleanup fuel x base f mem n (some 22)
  | width (fr : Cursor x base mem n (leaves f n)) (live : n < x.ids.length)
      (slot : mem (.localSlot 26) = .pointer (x.atRow n) none)
      (row : List Datum) (hit : x.rows[n]? = some row) (size : mem (.localSlot 31) = .bits row.length) :
      At lib cleanup fuel x base f mem n (some 23)
  | total (fr : Cursor x base mem n (leaves f n)) (done : n = x.ids.length)
      (lhs : mem (.localSlot 47) = .bits n) (rhs : mem (.localSlot 48) = .bits x.ids.length) :
      At lib cleanup fuel x base f mem n (some 24)
  | verified (fr : Cursor x base mem n (leaves f n)) (live : n < x.ids.length)
      (row : List Datum) (hit : x.rows[n]? = some row) (valid : row.length = x.width) (slot : mem (.localSlot 26) = .pointer (x.atRow n) none) :
      At lib cleanup fuel x base f mem n (some 26)
  | leaves₀ (fr : Cursor x base mem n (leaves f n)) (done : n = x.ids.length) :
      At lib cleanup fuel x base f mem n (some 28)
  | access (fr : Checked x base mem n (leaves f n)) (live : n < x.ids.length)
      (row : List Datum) (hit : x.rows[n]? = some row) (valid : row.length = x.width) :
      At lib cleanup fuel x base f mem n (some 29)
  | path₀ (fr : ReadyPath x base mem (leaves f n)) (done : n = x.ids.length) :
      At lib cleanup fuel x base f mem n (some 31)
  | child (idx : Nat) (row : List Datum) (fr : ReadyLeaf x base mem n (leaves f n) idx row)
      (live : n < x.ids.length) (key : x.ids[n]? = some idx)
      (hit : x.rows[n]? = some row) (valid : row.length = x.width) :
      At lib cleanup fuel x base f mem n (some 32)
  | checked (fr : Frame x base mem) (done : n = x.ids.length)
      (yes : mem (.localSlot 51) = .bits 1)
      (auth : Authenticated lib cleanup fuel x (leaves f n)) :
      At lib cleanup fuel x base f mem n (some 34)
  | hashed (fr : Hashed x base mem n (leaves f n) (f n)) (live : n < x.ids.length)
      (row : List Datum) (hit : x.rows[n]? = some row) (valid : row.length = x.width) :
      At lib cleanup fuel x base f mem n (some 35)
  | success₀ (fr : Frame x base mem) (done : n = x.ids.length)
      (auth : Authenticated lib cleanup fuel x (leaves f n)) :
      At lib cleanup fuel x base f mem n (some 36)
  | advanced (fr : Cursor x base mem n (leaves f (n+1))) (live : n < x.ids.length)
      (row : List Datum) (hit : x.rows[n]? = some row) (valid : row.length = x.width) :
      At lib cleanup fuel x base f mem n (some 38)
  | cleared (done : n = x.ids.length) (res : mem (.localSlot 0) = x.returned)
      (auth : Authenticated lib cleanup fuel x (leaves f n)) :
      At lib cleanup fuel x base f mem n (some 39)
  | finished (done : n = x.ids.length) (res : mem (.localSlot 0) = x.returned)
      (auth : Authenticated lib cleanup fuel x (leaves f n)) :
      At lib cleanup fuel x base f mem n none

def Reached (lib : Imports S) (cleanup : Dispose) (fuel : Nat) (x : Packet)
    (base : Heap) (f : Nat → Output) (mem : Heap) (n : Nat) (pc : Option Nat) : Prop :=
  Pre x n pc ∧ At lib cleanup fuel x base f mem n pc

def Advanced (lib : Imports S) (cleanup : Dispose) (fuel : Nat) (x : Packet)
    (base : Heap) (f : Nat → Output) (n j : Nat) (r : Next S) : Prop :=
  r.pc = target x n j ∧ Reached lib cleanup fuel x base f r.heap (nextIndex j n) r.pc

theorem live (stage : At lib cleanup fuel x base f mem n (some j)) : j ∈ route := by
  cases stage <;> decide

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcOpenStage
