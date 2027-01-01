module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPortSource

@[expose] public section
/-! Relate both physical reads to the verifier selected by the submitted public entry. -/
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
open HayateRustAccepted (Surface)
variable {plan : HayateRustFlow.Plan} {lines : List (Line α (State α T))} {line : Line α (State α T)}
    {k l offset : Nat} {target : Target} {lift : Bool} {cells : PortCells}
open HayateRustVerifiers (role)
variable {s : Surface} {b : Bool}

def AtRole (lib : Imports S) (pick : Decode α S) (entry : Input α S)
    (b : Bool) (cells : PortCells) :=
  let i := role b entry.api.kind
  ∃ fuel depth x mem xs post ans y a ps p ev m,
    VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps ∧
    p ∈ ps ∧ FromCaller cells.layouts.isSome cells p ev i m

theorem RoleRead.located (seen : RoleRead machine point input n cells) :
    AtRole machine point input (n == 0) cells := by
  obtain ⟨i,_,_,_,_,_,_,_,_,_,_,_,_,_,visit,member,call,_,roleAt⟩ := seen
  have eq := variant_role (reached_variant visit.1) roleAt
  subst i
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,visit,member,call⟩

theorem AtRole.switch_plain (seen : AtRole lib pick entry false cells) :
    cells.layouts = none := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,call⟩ := seen
  have loc := call.site
  apply call.read.plain
  cases eq : cells.layouts.isSome
  · rfl
  rw [eq] at loc
  cases kind : entry.api.kind <;> rw [kind] at loc <;> contradiction

theorem source_role (ok : (assembled radix other svc).Handles obj setup w device)
    (empty : portsOf input.start = [])
    (origin : PortAt (monitored (assembled radix other svc) obj setup w device) point input n ev)
    (read : portCells ev.taken ev.request.values = some cells) :
    AtRole (monitored (assembled radix other svc) obj setup w device) point input (n == 0) cells :=
  (read_role (svc.boundary ok) ok (route_table radix other svc) empty origin read).located

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
