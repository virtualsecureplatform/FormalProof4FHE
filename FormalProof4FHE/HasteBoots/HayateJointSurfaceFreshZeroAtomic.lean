module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroDraw

@[expose] public section
/-! Atomic zero-check imports use checked word arithmetic and a single vector of field draws. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Value)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply Request)
open HayateRustUllbcEffects (Change)
open HayateDesign (Setup)
open InputIndexedOracle (World)
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 64000
namespace MachineCode.Blocks.Fresh
open Erasure (Base State)
open Logged (Router)
open Loop.Wiring.Prelude (Radix Other)
open Cells (Output Choice)
variable {α S T : Type} {i j k d : Nat} {keep : List Nat} {b : Bool}
    {lib : Imports S} {mem : Heap} {req : Request} {xs : List Datum}
    {ans : Reply} {ch : Change} {it : DigestIter} {f : PureFn}
    {radix : Radix} {other : Other} {s : LinkServices α T}
    {machine : Imports (State α T)} {x y : Base T}
    {device : Imports (Base T)} {table : Router α T}
    {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
open HayateFlow (Cursor)
open HayateRustTokens (Token)
open Wire (Bytes)
open NativeTranscript (utf8)
open HayateRustGkr (sourceName)
variable {tag : Erasure.Note α} {state : T} {initial stop₀ : Cursor}
    {ts : List Token} {logs : List Bytes} {out : Output i j mem req} {rule : ActionRule}
    {ad : StatementAdapters} {r : RosterMethods} {reader : PortReader α} {checker : PureFn}
    {test : Reply → Prop} {method : CostMethod} {a : ServiceAction α T i j mem req}
variable {schedule : InitialSchedule} {writer₀ : HeaderWriter}
open Erasure (written)
open Logged (Script Op)
open HayateRustUllbcHeap renaming Address → Addr
open HayateTypedInput (typed marker)
variable {D : Type} {v : D} {label : Bytes} {width n : Nat}
    {start stop : State α T} {respond : List Nat → D}
open HayateRustUllbcHashState (message encode)
open HayateRustUllbcRelocate (value push pop map_eq)
open Loop.Wiring.Prelude (okValue)
variable {compute : PairMethod} {test₀ : DigitTest} {dims : Dimensions}
    {bytes₀ : Option Bytes} {tr ptr tablePtr : Addr} {words : List Datum}
variable {solo : Bool} {data₀ : Option Bytes} {ordinary : Cells.deferred i j = false}
    {hit : reference (siteHooks i j) ≠ none} {rule₀ : serviceRule i j = .binding label}
variable {build : SwitchBuilders}
variable {checks : EndChecks} {shape : ShapeBuilder}
    {put : Datum → Option Bytes} {values₀ : List Datum} {num : Nat}
structure AtomicRows where
  equality : List Datum → Nat → Nat → Option Datum
  split : List Datum → Nat → Nat → Option Datum

def rowMethod (read : List Datum → Nat → Nat → Option Datum) : PureFn := fun m args => do
  let [slice,.bits x,.bits y] := args | none
  read (← borrowSlice m slice) x y

def atomicFlag : PureFn := fun _ _ => some (.bits 1)

def boundedWord (n : Nat) :=
  if n < 2^64 then Datum.data 169 (some 1) [.bits n] else Datum.data 169 (some 0) []

def checkedWord (op : Nat → Nat → Nat) : PureFn := fun _ args =>
  match args with
  | [.bits n,.bits m] => some (boundedWord (op n m))
  | _ => none

def expectWord : PureFn := fun _ args =>
  match args with
  | [.data 169 (some 1) [.bits n],_] => some (.bits n)
  | _ => none

structure EqualityCalls (machine : Imports (State α T)) (ar : AtomicRows) : Prop where
  atomic : Records machine 74 0 (quietRead atomicFlag)
  multiply : Records machine 74 3 (quietRead (checkedWord Nat.mul))
  size : Records machine 74 6 (quietRead expectWord)
  draw : Records machine 74 10 primeRecord
  view : Records machine 74 14 (quietRead derefVec)
  rows : Records machine 74 19 (quietRead (rowMethod ar.equality))

structure CoinCalls (machine : Imports (State α T)) (ar : AtomicRows) : Prop where
  atomic : Records machine 84 0 (quietRead atomicFlag)
  multiply : Records machine 84 3 (quietRead (checkedWord Nat.mul))
  size : Records machine 84 6 (quietRead expectWord)
  add : Records machine 84 10 (quietRead (checkedWord Nat.add))
  count : Records machine 84 16 (quietRead expectWord)
  batch : Records machine 84 27 primeRecord
  draw : Records machine 84 28 primeRecord
  first : Records machine 84 33 (quietRead derefVec)
  mixing : Records machine 84 35 (quietRead (rowMethod ar.split))
  last : Records machine 84 37 (quietRead derefVec)
  sample : Records machine 84 39 (quietRead (rowMethod ar.split))

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
