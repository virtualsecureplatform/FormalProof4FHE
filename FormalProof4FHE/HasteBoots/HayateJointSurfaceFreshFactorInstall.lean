module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshFactorCalls

@[expose] public section
/-! Install the indexing, slice, factor and terminal methods for both paths as pure imports. -/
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

def LinkServices.factorSelect (s : LinkServices α T) (checks : EndChecks) :
    ∀ i j, Base T → (m : Heap) → (q : Request) → ServiceAction α T i j m q
  | 19,202,_,_,_ => installRead rfl derefVec
  | 19,206,_,_,_ => installRead rfl derefVec
  | 19,210,_,_,_ => installRead rfl derefVec
  | 19,215,_,_,_ => installRead rfl derefVec
  | 19,218,_,_,_ => installRead rfl checks.make
  | 19,224,_,_,_ => installRead rfl derefVec
  | 19,228,_,_,_ => installRead rfl checks.verify
  | 79,0,_,_,_ => installRead rfl vecIndex
  | 79,11,_,_,_ => installRead rfl vecIndex
  | 79,15,_,_,_ => installRead rfl derefVec
  | 79,19,_,_,_ => installRead rfl vecIndex
  | 79,24,_,_,_ => installRead rfl derefVec
  | 79,26,_,_,_ => installRead rfl vecIndex
  | 79,27,_,_,_ => installRead rfl derefVec
  | 79,28,_,_,_ => installRead rfl vecIndex
  | 79,29,_,_,_ => installRead rfl derefVec
  | 79,30,_,_,_ => installRead rfl checks.make
  | 79,35,_,_,_ => installRead rfl derefVec
  | 79,39,_,_,_ => installRead rfl checks.verify
  | i,j,x,m,q => s.base.select i j x m q

def LinkServices.factorTable (s : LinkServices α T) (checks : EndChecks) : LinkServices α T :=
  { s with base := { s.base with select := s.factorSelect checks } }

theorem LinkServices.factor_methods
    (ok : (linkTable radix other ad r reader checker
      (((((((s.factorTable checks).shapes shape).extractions.builders build).queries.known.points compute).counted.inputTests
        test₀).cipher dims).gates.stamps.prepared writer₀ schedule radix)).Handles obj setup w device) :
    FactorMethods (monitored (linkTable radix other ad r reader checker
      (((((((s.factorTable checks).shapes shape).extractions.builders build).queries.known.points compute).counted.inputTests
        test₀).cipher dims).gates.stamps.prepared writer₀ schedule radix)) obj setup w device) checks := by
  constructor <;> exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => rfl)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
