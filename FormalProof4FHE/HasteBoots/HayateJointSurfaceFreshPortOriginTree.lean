module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPortOriginStep

@[expose] public section
/-! Recover physical deferred calls at the correct log indices across nested Rust invocations. -/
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
variable {choice : Decode α (State α T)}

theorem origin_tree (boundary : Cells.Boundary (monitored table obj setup w device))
    (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (frame : Frame (monitored table obj setup w device) fuel depth i start mem xs post ans stop)
    (ret : passed i post)
    (reach : Reach (monitored table obj setup w device) (decode table point) input
      i start mem xs ans stop a) :
    Origins (PortOrigin (monitored table obj setup w device) (decode table point) input)
      start stop := by
  induction depth using Nat.strong_induction_on generalizing i start stop mem xs post ans a with
  | ind depth ih =>
    obtain ⟨ps,trace,_⟩ := frame.trace
    have order := raw_order boundary frame ret trace
      (markAt (decode table point) i a) ⟨a,start,start⟩
    have chain := raw_across boundary frame.top trace (decode table point) a
    refine chain.fold origins_refl (fun u v => u.then_origin v) ?_
    intro e seen
    obtain ⟨p,member,ref,hit,_,data⟩ := raw_source frame.top trace seen
    rw [order.passed e seen] at hit
    rw [data]
    cases dest : (site i ref).target with
    | foreign name =>
      exact origin_leaf ok routing ⟨reach,frame,ret,trace⟩ member hit dest
    | body j =>
      obtain ⟨pre,rest,pos⟩ := List.append_of_mem member
      have valid := (Loop.at_tail trace pos).1
      obtain ⟨ev,d,childPost,event,_,eq,child,success⟩ := valid.nested frame.top dest hit
      exact ih d (by omega) child success (.child reach frame ret trace member hit dest event)

theorem source_positions
    (ok : (assembled radix other svc).Handles obj setup w device)
    (done : children (monitored (assembled radix other svc) obj setup w device)
      fuel depth (rootId input.api) input.start input.heap (Port.arguments input.api input.gates) =
        some (Port.success,input.stop)) (point : Decode α (State α T)) :
    Origins (PortOrigin (monitored (assembled radix other svc) obj setup w device)
      (decode (assembled radix other svc) point) input) input.start input.stop := by
  cases depth with
  | zero => contradiction
  | succ depth =>
    obtain ⟨_,_,_,frame,ret⟩ := Port.frame done
    exact origin_tree (svc.boundary ok) ok (route_table radix other svc) frame ret .first

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
