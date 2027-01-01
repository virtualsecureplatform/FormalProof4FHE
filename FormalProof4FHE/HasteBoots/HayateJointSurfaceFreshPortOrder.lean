module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshWrapperParent

@[expose] public section
/-! Check which private calls enter with zero or one completed openings throughout the Rust schedule. -/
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

def indexedFrame (i : Nat) :=
  (i < 8 || (17 ≤ i && i ≤ 20) || (31 ≤ i && i ≤ 34))

def firstIndex (i : Nat) := if 17 ≤ i ∧ i ≤ 20 then 1 else 0

def atIndex (i n : Nat) : Target → Bool
  | .foreign _ => true
  | .body k =>
    if indexedFrame k then indexedFrame i && n == firstIndex k
    else if wrapper k then indexedFrame i && n == firstIndex i
    else true

def orderedPlan (i n : Nat) : HayateRustFlow.Plan → Bool
  | [] => true
  | p :: ps =>
    let width := (childTraffic i (p.must.headD 0)).ports
    (p.loop.all fun l => (childTraffic i l).ports == 0 &&
      atIndex i n ((library i).sites l).target) &&
    (p.must.all fun l => (childTraffic i l).ports == width &&
      atIndex i n ((library i).sites l).target) &&
    orderedPlan i (n+width) ps

set_option maxHeartbeats 98000000 in
set_option maxRecDepth 99000 in
theorem index_table :
    (List.range count).all (fun i => orderedPlan i (firstIndex i) (library i).plan) = true := by
  decide +kernel

theorem call_index (here : atIndex i n (.body k) = true)
    (checked : indexedFrame k = true) :
    indexedFrame i = true ∧ n = firstIndex k := by
  simpa only [atIndex,checked,ite_true,Bool.and_eq_true,beq_iff_eq] using here

theorem port_index (here : atIndex i n (.body (deferredEntry lift)) = true) :
    indexedFrame i = true ∧ n = firstIndex i := by
  have ok : (indexedFrame i && n == firstIndex i) = true := by cases lift <;> exact here
  simpa only [Bool.and_eq_true,beq_iff_eq] using ok

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
