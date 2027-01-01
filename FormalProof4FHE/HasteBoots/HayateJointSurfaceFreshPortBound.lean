module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPortReadRoutes

@[expose] public section
/-! Pair each accepted record with the data read by its own foreign call after the Rust argument moves. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call Model Guard Expr)
open HayateRustMir (Method Tick Register SiteRef events Walk)
open HayateRustOperands (Journal Ready evaluate)
open HayateRustAvailable (Timely Timeline Available Needed)
open HayateRustDataFlow (Stable Mode)
open HayateRustSimulation (Permitted accepting)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
variable {α S : Type} {i j n fuel depth : Nat} {a c : Call α} {m : Model α}
    {reg : Journal α} {ref : SiteRef} {r : Register} {code : Method}
    {ticks before rest more : StepsOf α S} {g : Guard} {mode : Mode}
    {span : HayateRustRun.Span α S} {es : List Expr}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {x y : S} {mem post : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {pre ps tail : List (Passage S)}
open HayateRustFlow (Follows Event Plan)
open HayateRustRun (Line Across Effects)
open HayateRustCalls (Target)
open HayateRustSimulation (events_append events_test)
variable {D : Type} {mark : D} {ts : List (Tick D)} {pc : Option Nat}
    {es₀ : List (Line α S)} {e : Line α S}
open Erasure (Base State watch project)
open Logged (Router)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open Loop.Wiring.Prelude (Radix Other)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop mid : State α T}
    {point : Decode α (State α T)} {machine : Imports (State α T)}
    {input : Input α (State α T)} {step₀ : Passage (State α T)}
    {path : List (Passage (State α T))} {ev : Receipt} {reg : ArgumentsAt α}
    {svc : Cells.Services α T} {radix : Radix} {other : Other}
    {name : String} {P : Nat → ArgumentsAt α → Prop}
open HayateRustUllbcCall (Request)
open Cells (Choice Services)
open HayateLocations (Version)
variable {req : Request} {st : Base T} {k : Nat} {b : Bool} {v : Version}
    {ad : StatementAdapters} {rosters : RosterMethods}
variable {read : PortReader α}

def PortAt (lib : Imports (State α T)) (pick : Decode α (State α T))
    (input : Input α (State α T)) (n : Nat) (ev : Receipt) :=
  ∃ i fuel depth x mem xs post ans y a ps p,
    VisitedFrame lib pick input fuel depth i x mem xs post ans y a ps ∧ p ∈ ps ∧
    port i p.number = true ∧ p.event = some ev ∧
    lib.foreign i p.number p.start ev.taken ev.request = some (ev.answer,p.stop) ∧
    (portsOf p.start).length = n

theorem PortOrigin.physical
    (origin : PortOrigin (monitored table obj setup w device) (decode table point) input n reg)
    (ok : table.Handles obj setup w device) (mapped : ReadsPorts table read) :
    ∃ ev, PortAt (monitored table obj setup w device) (decode table point) input n ev ∧
      read ev.taken ev.request.values = some (PortData.fields reg) := by
  obtain ⟨i,_,_,_,_,_,_,_,_,a,_,p,ev,visit,member,valid,event,hit,idx,rfl⟩ := origin
  refine ⟨ev,⟨_,_,_,_,_,_,_,_,_,_,_,_,visit,member,valid,event,hit,idx⟩,?_⟩
  rw [decode,event]
  exact mapped _ _ _ _ _ (point i a p) valid (port_live ok hit)

theorem read_at
    (ok : (assembled radix other svc).Handles obj setup w device)
    (mapped : ReadsPorts (assembled radix other svc) read)
    (done : children (monitored (assembled radix other svc) obj setup w device)
      fuel depth (rootId input.api) input.start input.heap (Port.arguments input.api input.gates) =
        some (Port.success,input.stop)) (point : Decode α (State α T))
    (empty : portsOf input.start = [])
    (got : (portsOf input.stop)[n]? = some reg) :
    ∃ ev, PortAt (monitored (assembled radix other svc) obj setup w device)
      (decode (assembled radix other svc) point) input n ev ∧
      read ev.taken ev.request.values = some (PortData.fields reg) := by
  rcases source_positions ok done point n reg got with old | origin
  · rw [empty,List.getElem?_nil] at old
    contradiction
  exact origin.physical ok mapped

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
