module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshQueryPush

@[expose] public section
/-! Check the actual protected dispatch for query indexing, allocation, append and both digit messages. -/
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
structure QueryMethods (machine : Imports (State α T)) (compute : PairMethod) : Prop where
  known : KnownMethods machine compute
  direct : Records machine 19 101 (digitRecord true)
  batch : Records machine 20 135 (digitRecord false)
  index : ReadOnlyAt machine 78 0 vecIndex
  empty : ReadOnlyAt machine 64 0 emptySources
  push : Records machine 64 11 (quietEdit pushQueries)

def LinkServices.querySelect (s : LinkServices α T) :
    ∀ i j, Base T → (m : Heap) → (q : Request) → ServiceAction α T i j m q
  | 19,101,x,m,q => digitWrite true x m q rfl (by decide +kernel) rfl
  | 20,135,x,m,q => digitWrite false x m q rfl (by decide +kernel) rfl
  | 78,0,_,_,_ => installRead rfl vecIndex
  | 64,0,_,_,_ => installRead rfl emptySources
  | 64,11,_,m,q => pushAt m q
  | i,j,x,m,q => s.base.select i j x m q

def LinkServices.queries (s : LinkServices α T) : LinkServices α T :=
  { s with base := { s.base with select := s.querySelect } }

theorem LinkServices.query_methods
    (ok : (linkTable radix other ad r reader checker
      ((((s.queries.known.points compute).counted.inputTests test₀).cipher dims).gates.stamps.prepared
        writer₀ schedule radix)).Handles obj setup w device) :
    QueryMethods (monitored (linkTable radix other ad r reader checker
      ((((s.queries.known.points compute).counted.inputTests test₀).cipher dims).gates.stamps.prepared
        writer₀ schedule radix)) obj setup w device) compute := by
  refine ⟨LinkServices.known_methods ok,?_,?_,?_,?_,?_⟩
  · apply recorded_at ok
    intro x m q
    rw [link_protected rfl rfl]
    exact digit_written (solo := true) (ordinary := rfl) (hit := by decide +kernel) rfl
  · apply recorded_at ok
    intro x m q
    rw [link_protected rfl rfl]
    exact digit_written (solo := false) (ordinary := rfl) (hit := by decide +kernel) rfl
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => rfl)
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => rfl)
  apply recorded_at ok
  intro x m q
  rw [link_protected rfl rfl]
  exact records_query_push

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
