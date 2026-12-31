module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUniformFrame

@[expose] public section
/-!
# Control flow and equality of each consumed prefix
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUniformState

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


open HayateRustUllbcUniformFrame
open HayateRustUllbcParameterServices (remaining takeOne)
variable {x : Test} {f : Side}

def SidePath : Side → List Nat
  | .role0 => [0,2,4,5,6,9,13,16,19,21,23,24,26,28,30,29,31,32,33,34,37,40,43]
  | .role2 => [0,2,4,5,6,9,13,15,18,20,22,21,23,24,25,26,29,32,35]

def successor (f : Side) (n : Nat) : Nat → Option Nat :=
  match f with
  | .role0 => fun j => match j with
    | 0 => some 2
    | 2 => some 4
    | 4 => some 5
    | 5 => some 6
    | 6 => some 9
    | 9 => some 13
    | 13 => some 16
    | 16 => some 19
    | 19 => some 21
    | 21 => some 23
    | 23 => some 24
    | 24 => some 26
    | 26 => if n < f.order.length then some 29 else some 28
    | 28 => some 30
    | 30 => none
    | 29 => some 31
    | 31 => some 32
    | 32 => some 33
    | 33 => some 34
    | 34 => some 37
    | 37 => some 40
    | 40 => some 43
    | 43 => some 24
    | _ => none
  | .role2 => fun j => match j with
    | 0 => some 2
    | 2 => some 4
    | 4 => some 5
    | 5 => some 6
    | 6 => some 9
    | 9 => some 13
    | 13 => some 15
    | 15 => some 18
    | 18 => if n < f.order.length then some 21 else some 20
    | 20 => some 22
    | 22 => none
    | 21 => some 23
    | 23 => some 24
    | 24 => some 25
    | 25 => some 26
    | 26 => some 29
    | 29 => some 32
    | 32 => some 35
    | 35 => some 15
    | _ => none

def cursor (f : Side) (n j : Nat) := if j = f.pick 43 35 then n+1 else n

inductive Phase (f : Side) (x : Test) (base mem : Heap) (n : Nat) : Option Nat → Prop
  | init (fr : LiveFrame x base mem) (zero : n = 0) :
      Phase f x base mem n (some 0)
  | first (fr : LiveFrame x base mem) (zero : n = 0)
      (out : mem (.localSlot 5) = wrapped x.anchor) :
      Phase f x base mem n (some 2)
  | converted (fr : LiveFrame x base mem) (zero : n = 0)
      (out : mem (.localSlot 4) = mapped f x.anchor) :
      Phase f x base mem n (some 4)
  | branch (fr : LiveFrame x base mem) (zero : n = 0)
      (out : mem (.localSlot 3) = tested f x.anchor) :
      Phase f x base mem n (some 5)
  | checked (fr : LiveFrame x base mem) (zero : n = 0)
      (out : mem (.localSlot 3) = tested f x.anchor) :
      Phase f x base mem n (some 6)
  | gather (fr : StartFrame x base mem) (zero : n = 0) :
      Phase f x base mem n (some 9)
  | picked (main : f = .role0) (fr : Picked x base mem) (zero : n = 0)
      (ix : mem (.localSlot 19) = .bits 0) :
      Phase f x base mem n (some 13)
  | six (main : f = .role0) (fr : Six x base mem) (zero : n = 0)
      (ix : mem (.localSlot 22) = .bits 1) :
      Phase f x base mem n (some 16)
  | seven (main : f = .role0) (fr : Seven x base mem) (zero : n = 0)
      (ix : mem (.localSlot 25) = .bits 2) :
      Phase f x base mem n (some 19)
  | eight (main : f = .role0) (fr : Eight x base mem) (zero : n = 0)
      (ix : mem (.localSlot 28) = .bits 3) :
      Phase f x base mem n (some 21)
  | iter (fr : Held x base mem) (zero : n = 0)
      (ready : mem (.localSlot 11) = x.iter f 0) :
      Phase f x base mem n (some (f.pick 23 13))
  | loop (fr : Loop f x base mem n) :
      Phase f x base mem n (some (f.pick 24 15))
  | more (fr : Active f x base mem n)
      (val : mem (.localSlot (f.pick 31 18)) = yielded f x n) :
      Phase f x base mem n (some (f.pick 26 18))
  | empty (val : mem (.localSlot (f.pick 31 18)) = exhausted)
      (stop : n = f.order.length) (all : Agrees f x) :
      Phase f x base mem n (some (f.pick 26 18))
  | drop (stop : n = f.order.length) (all : Agrees f x) :
      Phase f x base mem n (some (f.pick 28 20))
  | exit (stop : n = f.order.length) (all : Agrees f x) :
      Phase f x base mem n (some (f.pick 30 22))
  | item (fr : Active f x base mem n)
      (val : mem (.localSlot (f.pick 31 18)) = yielded f x n) :
      Phase f x base mem n (some (f.pick 29 21))
  | received (fr : Active f x base mem n)
      (val : mem (.localSlot (f.pick 41 28)) = wrapped (x.current f n)) :
      Phase f x base mem n (some (f.pick 31 23))
  | mapped₁ (fr : Active f x base mem n)
      (val : mem (.localSlot (f.pick 40 27)) = mapped f (x.current f n)) :
      Phase f x base mem n (some (f.pick 32 24))
  | branch₁ (fr : Active f x base mem n)
      (val : mem (.localSlot (f.pick 39 26)) = tested f (x.current f n)) :
      Phase f x base mem n (some (f.pick 33 25))
  | test (fr : Active f x base mem n)
      (val : mem (.localSlot (f.pick 39 26)) = tested f (x.current f n)) :
      Phase f x base mem n (some (f.pick 34 26))
  | decide (fr : Active f x base mem n)
      (val : mem (.localSlot (f.pick 39 26)) = tested f (x.current f n))
      (neq : mem (.localSlot (f.pick 36 23)) = .bits (differs f x n).toNat) :
      Phase f x base mem n (some (f.pick 37 29))
  | same (fr : Active f x base mem n)
      (val : mem (.localSlot (f.pick 39 26)) = tested f (x.current f n))
      (ok : x.current f n = x.anchor) :
      Phase f x base mem n (some (f.pick 40 32))
  | back (fr : Loop f x base mem (n+1)) :
      Phase f x base mem n (some (f.pick 43 35))
  | done (out : mem (.localSlot 0) = result f) (all : Agrees f x) :
      Phase f x base mem n none

def Advanced (f : Side) (x : Test) (base : Heap) (n j : Nat) (r : Next S) :=
  r.pc = successor f n j ∧ Phase f x base r.heap (cursor f n j) r.pc

theorem first (f : Side) (x : Test) (base : Heap) :
    Phase f x base (enter (method f) base x.args) 0 (some 0) := by
  cases f <;> exact .init ⟨mirror _ _ _,rfl⟩ rfl

theorem live (state : Phase f x base mem n (some j)) : j ∈ SidePath f := by
  cases state <;> subst_vars <;> first | decide | cases f <;> decide

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUniformState
