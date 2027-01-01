module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPortPlan

@[expose] public section
/-! Infer the log offset at each executed call, including calls inside unobserved helper frames. -/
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

theorem inactive_at (inactive : indexedFrame i = false) (a b : Nat) (t : Target) :
    atIndex i a t = atIndex i b t := by
  cases t with
  | foreign => rfl
  | body k =>
    simp only [atIndex,inactive,Bool.false_and]

theorem inactive_plan (inactive : indexedFrame i = false) (a b : Nat) (plan : HayateRustFlow.Plan) :
    orderedPlan i a plan = orderedPlan i b plan := by
  induction plan generalizing a b with
  | nil => rfl
  | cons p ps ih =>
    rw [orderedPlan,orderedPlan]
    simp only [inactive_at inactive a b]
    rw [ih (a + _) (b + _)]

def OnSchedule (i : Nat) (st : State α T) :=
  indexedFrame i = true → (watch st).openings.length = firstIndex i

theorem scheduled_plan (ok : OnSchedule i start) (top : i < count) :
    orderedPlan i (watch start).openings.length (library i).plan = true := by
  have checked := List.all_eq_true.mp index_table i (List.mem_range.mpr top)
  cases h : indexedFrame i with
  | false =>
    rw [inactive_plan h _ (firstIndex i)]
    exact checked
  | true =>
    rw [ok h]
    exact checked

theorem scheduled_call (boundary : Cells.Boundary (monitored table obj setup w device))
    (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (frame : Frame (monitored table obj setup w device) fuel depth i start mem xs post ans stop)
    (ret : passed i post)
    (trace : Execution (handler (monitored table obj setup w device) fuel depth)
      device.cleanup i post stop (some 0) (enter i mem xs) start path)
    (clock : OnSchedule i start) (member : step₀ ∈ path)
    (hit : Tick.call ref true (markAt point i a step₀) ∈ step₀.notes i (markAt point i a step₀)) :
    atIndex i (watch step₀.start).openings.length (site i ref).target = true := by
  have order := raw_order boundary frame ret trace (markAt point i a) ⟨a,start,start⟩
  have chain := raw_across boundary frame.top trace point a
  have all : ∀ e ∈ events (journal i (markAt point i a) path),
      (childTraffic i e.letter).Sync e.data.start e.data.stop := by
    intro e seen
    obtain ⟨p,member,ref,live,letter,data⟩ := raw_source frame.top trace seen
    rw [order.passed e seen] at live
    obtain ⟨pre,rest,pos⟩ := List.append_of_mem member
    have valid := (Loop.at_tail trace pos).1
    rw [childTraffic,letter,data,←(compiled_methods i).table]
    change (traffic (site i ref).target).Sync p.start p.stop
    cases dest : (site i ref).target with
    | foreign name =>
      exact traffic_leaf (leaf (a := a) (point := point) ok routing frame.top valid live dest)
    | body j =>
      obtain ⟨_,_,_,_,_,_,child,success⟩ := valid.nested frame.top dest live
      exact (raw_tree boundary ok routing child success point a).sync
  rw [site,(compiled_methods i).table]
  exact ordered_calls order chain (scheduled_plan clock frame.top) all _ (raw_seen member hit)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
