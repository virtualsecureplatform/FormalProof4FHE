module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroAtomic

@[expose] public section
/-! Install the actual single and batch prime challenges and the row operations. -/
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
variable {batch : ShapeOperations}
variable {ar : AtomicRows}

def LinkServices.atomicSelect (s : LinkServices α T) (ar : AtomicRows) :
    ∀ i j, Base T → (m : Heap) → (q : Request) → ServiceAction α T i j m q
  | 74,0,_,_,_ => installRead rfl atomicFlag
  | 74,3,_,_,_ => installRead rfl (checkedWord Nat.mul)
  | 74,6,_,_,_ => installRead rfl expectWord
  | 74,10,x,m,q => primeAt rfl (by decide +kernel) rfl x m q
  | 74,14,_,_,_ => installRead rfl derefVec
  | 74,19,_,_,_ => installRead rfl (rowMethod ar.equality)
  | 84,0,_,_,_ => installRead rfl atomicFlag
  | 84,3,_,_,_ => installRead rfl (checkedWord Nat.mul)
  | 84,6,_,_,_ => installRead rfl expectWord
  | 84,10,_,_,_ => installRead rfl (checkedWord Nat.add)
  | 84,16,_,_,_ => installRead rfl expectWord
  | 84,27,x,m,q => primeAt rfl (by decide +kernel) rfl x m q
  | 84,28,x,m,q => primeAt rfl (by decide +kernel) rfl x m q
  | 84,33,_,_,_ => installRead rfl derefVec
  | 84,35,_,_,_ => installRead rfl (rowMethod ar.split)
  | 84,37,_,_,_ => installRead rfl derefVec
  | 84,39,_,_,_ => installRead rfl (rowMethod ar.split)
  | i,j,x,m,q => s.base.select i j x m q

def LinkServices.atomicRows (s : LinkServices α T) (ar : AtomicRows) : LinkServices α T :=
  { s with base := { s.base with select := s.atomicSelect ar } }

theorem LinkServices.equality_calls
    (ok : (linkTable radix other ad r reader checker
      (((((((((s.atomicRows ar).bindShapes batch).factorTable checks).shapes shape).extractions.builders build).queries.known.points compute).counted.inputTests
        test₀).cipher dims).gates.stamps.prepared writer₀ schedule radix)).Handles obj setup w device) :
    EqualityCalls (monitored (linkTable radix other ad r reader checker
      (((((((((s.atomicRows ar).bindShapes batch).factorTable checks).shapes shape).extractions.builders build).queries.known.points compute).counted.inputTests
        test₀).cipher dims).gates.stamps.prepared writer₀ schedule radix)) obj setup w device) ar := by
  constructor
  all_goals
    apply recorded_at ok
    intro x m q
    rw [link_select (by rfl)]
  · exact records_read (ordinary := rfl) atomicFlag
  · exact records_read (ordinary := rfl) (checkedWord Nat.mul)
  · exact records_read (ordinary := rfl) expectWord
  · exact records_prime (ordinary := rfl) (hit := by decide +kernel) (general := rfl)
  · exact records_read (ordinary := rfl) derefVec
  · exact records_read (ordinary := rfl) (rowMethod ar.equality)

theorem LinkServices.coin_calls
    (ok : (linkTable radix other ad r reader checker
      (((((((((s.atomicRows ar).bindShapes batch).factorTable checks).shapes shape).extractions.builders build).queries.known.points compute).counted.inputTests
        test₀).cipher dims).gates.stamps.prepared writer₀ schedule radix)).Handles obj setup w device) :
    CoinCalls (monitored (linkTable radix other ad r reader checker
      (((((((((s.atomicRows ar).bindShapes batch).factorTable checks).shapes shape).extractions.builders build).queries.known.points compute).counted.inputTests
        test₀).cipher dims).gates.stamps.prepared writer₀ schedule radix)) obj setup w device) ar := by
  constructor
  all_goals
    apply recorded_at ok
    intro x m q
    rw [link_select (by rfl)]
  · exact records_read (ordinary := rfl) atomicFlag
  · exact records_read (ordinary := rfl) (checkedWord Nat.mul)
  · exact records_read (ordinary := rfl) expectWord
  · exact records_read (ordinary := rfl) (checkedWord Nat.add)
  · exact records_read (ordinary := rfl) expectWord
  · exact records_prime (ordinary := rfl) (hit := by decide +kernel) (general := rfl)
  · exact records_prime (ordinary := rfl) (hit := by decide +kernel) (general := rfl)
  · exact records_read (ordinary := rfl) derefVec
  · exact records_read (ordinary := rfl) (rowMethod ar.split)
  · exact records_read (ordinary := rfl) derefVec
  · exact records_read (ordinary := rfl) (rowMethod ar.split)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
