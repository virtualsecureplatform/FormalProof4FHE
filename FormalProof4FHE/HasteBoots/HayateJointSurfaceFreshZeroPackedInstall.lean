module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroPackedMethods

@[expose] public section
/-! Resolve the packed verifier imports at the four checked Rust call sites. -/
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
variable {ar : AtomicRows} {alg : FirstOperations} {putLine : List Datum → Option Bytes}
variable {arith : LaneOperations}
variable {updateRound : RoundValues}
variable {checkRows : CheckRows}
def LinkServices.packedSelect (s : LinkServices α T) (checkRows : CheckRows) :
    ∀ i j, Base T → (m : Heap) → (q : Request) → ServiceAction α T i j m q
  | 26,10,_,_,_ => installRead rfl derefVec
  | 26,13,_,_,_ => installRead rfl (checkDimensions checkRows)
  | 26,24,_,_,_ => installRead rfl cloneLine
  | 26,27,_,_,_ => installRead rfl derefVec
  | i,j,x,m,q => s.base.select i j x m q

def LinkServices.packedProofs (s : LinkServices α T) (checkRows : CheckRows) : LinkServices α T :=
  { s with base := { s.base with select := s.packedSelect checkRows } }

theorem LinkServices.packed_calls
    (ok : (linkTable radix other ad r reader checker
      ((((((((((((((s.packedProofs checkRows).packedRounds putLine compute updateRound).lanes arith).bindClaim putLine).firstRound alg compute).atomicRows ar).bindShapes batch).factorTable checks).shapes shape).extractions.builders build).queries.known.points compute).counted.inputTests
        test₀).cipher dims).gates.stamps.prepared writer₀ schedule radix)).Handles obj setup w device) :
    PackedCalls (monitored (linkTable radix other ad r reader checker
      ((((((((((((((s.packedProofs checkRows).packedRounds putLine compute updateRound).lanes arith).bindClaim putLine).firstRound alg compute).atomicRows ar).bindShapes batch).factorTable checks).shapes shape).extractions.builders build).queries.known.points compute).counted.inputTests
        test₀).cipher dims).gates.stamps.prepared writer₀ schedule radix)) obj setup w device) checkRows := by
  constructor
  all_goals
    apply recorded_at ok
    intro x m q
    rw [link_select (by rfl)]
  · exact records_read (ordinary := rfl) derefVec
  · exact records_read (ordinary := rfl) (checkDimensions checkRows)
  · exact records_read (ordinary := rfl) cloneLine
  · exact records_read (ordinary := rfl) derefVec

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
