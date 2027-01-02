module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBuildCalls

@[expose] public section
/-! Install the claim assembly adapters at the executed direct and batch call sites. -/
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
def LinkServices.buildSelect (s : LinkServices α T) (build : SwitchBuilders) :
    ∀ i j, Base T → (m : Heap) → (q : Request) → ServiceAction α T i j m q
  | 19,247,_,_,_ => installRead rfl (build.pair true)
  | 19,249,_,_,_ => installRead rfl (build.pair false)
  | 19,252,_,_,_ => installRead rfl build.single
  | 20,318,_,_,_ => installRead rfl derefVec
  | 20,322,_,_,_ => installRead rfl (build.group true)
  | 20,326,_,_,_ => installRead rfl derefVec
  | 20,331,_,_,_ => installRead rfl (build.group false)
  | 20,335,_,_,_ => installRead rfl derefVec
  | 20,339,_,_,_ => installRead rfl derefVec
  | 20,343,_,_,_ => installRead rfl derefVec
  | 20,347,_,_,_ => installRead rfl build.batch
  | i,j,x,m,q => s.base.select i j x m q

def LinkServices.builders (s : LinkServices α T) (build : SwitchBuilders) : LinkServices α T :=
  { s with base := { s.base with select := s.buildSelect build } }

theorem LinkServices.build_methods
    (ok : (linkTable radix other ad r reader checker
      (((((s.builders build).queries.known.points compute).counted.inputTests test₀).cipher dims).gates.stamps.prepared
        writer₀ schedule radix)).Handles obj setup w device) :
    BuildMethods (monitored (linkTable radix other ad r reader checker
      (((((s.builders build).queries.known.points compute).counted.inputTests test₀).cipher dims).gates.stamps.prepared
        writer₀ schedule radix)) obj setup w device) build := by
  constructor <;> exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => rfl)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
