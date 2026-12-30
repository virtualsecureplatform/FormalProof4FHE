module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLeafPush

@[expose] public section
/-!
# Track unconsumed table rows and observations across the actual execution
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcLeafRoute

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End Step Operand Place)
open HayateRustUllbcHeap (Datum Heap Root Address)
open HayateRustUllbcRvalue (step assign evaluate)
open HayateRustUllbcSlotEffects (intact arguments moved body exit)
open HayateRustUllbcReadOnlyCalls (Quiet keeps)
open HayateRustUllbcGuards (separate avoids follow need)
open HayateRustUllbcSeparate (writing taking)
open HayateRustUllbcLength (targets destination)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcGuardTail (SafeDrop dropped later)
open HayateRustUllbcHashState (Output digest Read service Bytes)
open HayateRustUllbcCall (Reply Request prepare prepared)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcDriver (Handler Receipt call invoke block run Next)
open HayateRustUllbcStack (Frame Imports Child handler children)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcTableServices (Eval helpers)
open HayateRustUllbcReplay (Good completed)
open HayateRustUllbcResultCall (assigned)
open HayateRustUllbcStackReturn (at_site Returned)
open HayateRustUllbcGuardMoves (original transferred)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcMove (take takeAll)
open HayateRustUllbcDigestReturns (Produced library)
open HayateRustUllbcStore (replace root_eq write)
open HayateRustUllbcCallSites (primary)
open HayateRustReturnValues (target)
open HayateRustUllbcGroupSlice (firstBlock flag flag_lt)
open HayateRustUllbcRelocate (value push address map_eq)
open HayateRustUllbcMirror (enter mirror Mirror)
open HayateRustUllbcLeafSlots (result vector each Run handlerFor method top ticket)
open HayateRustUllbcBranchReads (read_slot)
open HayateRustUllbcExit (asserted)
open HayateRustUllbcCallbackChild (forwarded)
open HayateRustUllbcCallbackFrame (twice)
open HayateRustUllbcGroupFields (edit edited)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcTableBorrows (reborrow)
open HayateRustUllbcExit (success)
open HayateRustUllbcGuardRun (continuation)
open HayateRustUllbcWorkerInputs (producing)
open HayateRustUllbcWorkerLibrary (scheduled)
open HayateRustUllbcLocalLibrary (restrict)
open HayateRustUllbcLeafLayout
open HayateRustUllbcLeafStart
open HayateRustUllbcLeafCounts
open HayateRustUllbcLeafBuffers
open HayateRustUllbcLeafPosition
open HayateRustUllbcLeafJoinArgs
open HayateRustUllbcLeafJoin
open HayateRustUllbcLeafPick
open HayateRustUllbcLeafRow
open HayateRustUllbcLeafHashArgs
open HayateRustUllbcLeafHashed
open HayateRustUllbcLeafBorrow (pushCall)
open HayateRustUllbcLeafPush
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k n d u fuel depth gas : Nat} {bb : BasicBlock} {inv : Invocation}
    {s t : S} {mem post after out : Heap} {r : Next S} {pc : Option Nat}
    {a : Reply} {ev : Option Receipt} {xs : List Datum}
    {lib : Imports S} {cleanup : Dispose} {h env : Handler S} {p : Local}
    {orders : Order S} {child : Child S} {read : Read} {e : End} {v : Datum} {z : Output}
variable {eval : Eval} {req : Request} {cur : Heap}
variable {ds : List Output} {msg : Bytes}
variable {addr : Address} {cap len : Nat}
variable {base prior : Heap} {index : Nat}
variable {ans : Reply} {row scratch : List Datum} {x : Nat}
variable {l : Layout}
structure Row where
  index : Nat
  values : List Datum
  output : Output

/-- Keep the index read and successful join at every position. -/
def Ready (eval : Eval) (base : Heap) (l : Layout) (k : Nat) (rows : List Row) :=
  k + rows.length = l.ids.length ∧
    ∀ j x, rows[j]? = some x →
      l.ids[k+j]? = some x.index ∧ l.Joined eval base (k+j) x.values

variable {rs : List Row} {item : Row}

theorem Ready.prepend (hit : l.ids[k]? = some item.index)
    (joined : l.Joined eval base k item.values) (ok : Ready eval base l (k+1) rs) :
    Ready eval base l k (item::rs) := by
  obtain ⟨size,get⟩ := ok
  refine ⟨by rw [List.length_cons]; omega,?_⟩
  intro j x h
  cases j with
  | zero =>
    have same : item = x := Option.some.inj h
    subst x
    exact ⟨hit,joined⟩
  | succ j =>
    rw [show k + (j+1) = k+1 + j by omega]
    exact get j x h

def route : List Nat := [0,2,4,6,7,11,15,17,20,23,25,28,30,31,33,36,38,40,41,42,26,29]

def next (rows : List Row) : Nat → Option Nat
  | 0 => some 2
  | 2 => some 4
  | 4 => some 6
  | 6 => some 7
  | 7 => some 11
  | 11 => some 15
  | 15 => some 17
  | 17 => some 20
  | 20 => some 23
  | 23 => some (if rows.isEmpty then 26 else 25)
  | 25 => some 28
  | 28 => some 30
  | 30 => some 31
  | 31 => some 33
  | 33 => some 36
  | 36 => some 38
  | 38 => some 40
  | 40 => some 41
  | 41 => some 42
  | 42 => some 20
  | 26 => some 29
  | _ => none

def remaining (rows : List Row) (j : Nat) := if j = 40 then rows.tail else rows

def observed (base : Heap) (l : Layout) (rows : List Row) (j : Nat) (mem : Heap) (r : Next S) :
    Prop :=
  match j with
  | 0 => r.heap (.localSlot 13) = .bits l.ids.length
  | 2 => r.heap (.localSlot 9) = checked.value
  | 4 => r.heap (.localSlot 8) = unitFlow
  | 6 => mem (.localSlot 8) = unitFlow
  | 7 => r.heap (.localSlot 20) = .bits l.ids.length
  | 20 => r.heap (.localSlot 26) = .bits l.ids.length
  | 25 => ∃ row, r.heap (.localSlot 30) = (assembled row).value
  | 28 => ∃ row, r.heap (.localSlot 29) = rowFlow row
  | 30 | 31 => ∃ row, mem (.localSlot 29) = rowFlow row
  | 33 => r.heap (.localSlot 49) = .bits l.ids.length
  | 36 => r.heap (.localSlot 51) = .bits l.nm
  | 40 => ∃ x rest, rows = x::rest ∧ ReceiptOf base l x.values x.index x.output r.receipt
  | 26 => ∃ ds, r.heap (.localSlot 0) = result ds
  | 29 => ∃ ds, mem (.localSlot 0) = result ds
  | _ => True
/-- The list is the unconsumed suffix of the actual hash calls.
    It advances exactly when the private invocation is observed. -/
inductive Follows (h : Handler S) (cleanup : Dispose) (base : Heap) (l : Layout) :
    List Row → Option Nat → Heap → S → Prop
  | stop {mem : Heap} {s : S} : Follows h cleanup base l [] none mem s
  | cons {j : Nat} {rs : List Row} {bb : BasicBlock} {mem : Heap} {s : S} {r : Next S}
      (atSource : source method j = some bb) (live : bb.number ∈ route)
      (ran : block h cleanup method bb mem s = some r)
      (go : r.pc = next rs bb.number) (seen : observed base l rs bb.number mem r)
      (tail : Follows h cleanup base l (remaining rs bb.number) r.pc r.heap r.state) :
      Follows h cleanup base l rs (some j) mem s

theorem follow (pre : Follows h cleanup base l rs (some bb.number) mem s)
    (hit : source method bb.number = some bb)
    (ran : block h cleanup method bb mem s = some r) :
    bb.number ∈ route ∧ r.pc = next rs bb.number ∧ observed base l rs bb.number mem r ∧
      Follows h cleanup base l (remaining rs bb.number) r.pc r.heap r.state := by
  cases pre with
  | cons lookup live move go seen tail =>
    cases Option.some.inj (hit.symm.trans lookup)
    cases Option.some.inj (ran.symm.trans move)
    exact ⟨live,go,seen,tail⟩

theorem link (hit : source method j = some (raw j))
    (live : j ∈ route) (ran : block h cleanup method (raw j) mem s = some r)
    (go : r.pc = next rs j) (seen : observed base l rs j mem r)
    (tail : Follows h cleanup base l (remaining rs j) (next rs j) r.heap r.state) :
    Follows h cleanup base l rs (some j) mem s := by
  have num := source_number hit
  refine .cons hit (num.symm ▸ live) ran (by rwa [num]) (by rwa [num]) ?_
  rwa [num,go]
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcLeafRoute
