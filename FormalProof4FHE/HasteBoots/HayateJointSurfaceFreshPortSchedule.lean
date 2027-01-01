module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRawTree

@[expose] public section
/-! Check the number of opening calls and the absence of transcript work after the last one. -/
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
open Erasure (Base State watch written)
open Logged (Router)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop : State α T}
    {point : Decode α (State α T)} {fx : Effects α S} {target : Target}
open HayateRustAccepted (Surface)
open HayateRustFlow (Stage)
variable {plan : HayateRustFlow.Plan} {st : Stage} {name : String}
    {em : Emission α (Base T)} {ts : List (Line α (State α T))}

/-- A positive count also promises that the pending parts of both logs
are empty on return. Silence preserves the entire pair of logs. -/
structure Traffic where
  ports : Nat
  silent : Bool

def traffic : Target → Traffic
  | .foreign name =>
    if name = verifyProjected then ⟨1,false⟩ else ⟨0,name == "mir::return"⟩
  | .body i =>
    if i < 8 ∨ 31 ≤ i ∧ i ≤ 34 then ⟨2,false⟩
    else if 17 ≤ i ∧ i ≤ 20 ∨ i = 35 ∨ i = 36 then ⟨1,false⟩
    else ⟨0,false⟩

def childTraffic (i l : Nat) := traffic ((library i).sites l).target

/-- The summary is a candidate. The checker below verifies every
alternative and loop letter against it, including the silent suffix. -/
def summary (i : Nat) : HayateRustFlow.Plan → Traffic
  | [] => ⟨0,true⟩
  | p :: ps =>
    let head := childTraffic i (p.must.headD 0)
    let rest := summary i ps
    ⟨head.ports + rest.ports,p.loop.isEmpty && head.silent && rest.silent⟩

def Traffic.composes (p q r : Traffic) :=
  decide (p.ports + q.ports = r.ports ∧
    (r.silent = true → p.silent = true ∧ q.silent = true) ∧
    (0 < r.ports → q.ports = 0 → q.silent = true ∧ 0 < p.ports))

def checkedTraffic (i : Nat) : HayateRustFlow.Plan → Bool
  | [] => true
  | p :: ps =>
    let whole := summary i (p :: ps)
    (p.loop.all fun l => (childTraffic i l).composes whole whole) &&
    (p.must.all fun l => (childTraffic i l).composes (summary i ps) whole) &&
    checkedTraffic i ps

def methodTraffic (i : Nat) :=
  checkedTraffic i (library i).plan &&
    (summary i (library i).plan).ports == (traffic (.body i)).ports

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 99000 in
theorem traffic_table : (List.range count).all methodTraffic = true := by
  decide +kernel

theorem traffic_root (s : Surface) : traffic (.body (rootId s)) = ⟨2,false⟩ := by
  cases s <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
