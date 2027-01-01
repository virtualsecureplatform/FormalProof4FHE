module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPortTraffic

@[expose] public section
/-! Prove the two opening boundaries of a successful instrumented evaluation from its tree. -/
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
open Loop.Wiring.Prelude (Radix Other)
open Cells (Services)
open Erasure (Book decorate)
variable {s : Surface} {svc : Services α T} {radix : Radix} {other : Other}
    {initial : Base T} {machine : Imports (State α T)}

theorem RawTree.sync (tree : RawTree machine fuel (Logged.effects obj setup w em)
    target a start stop) : (traffic target).Sync start stop := by
  induction tree with
  | foreign step => exact traffic_leaf step
  | @body i _ _ _ _ _ _ _ _ _ frame _ order bounds _ ih =>
    have tests := Bool.and_eq_true_iff.mp (List.all_eq_true.mp traffic_table i
      (List.mem_range.mpr frame.top))
    have sync := traffic_plan order bounds tests.1 ih
    have eq := beq_iff_eq.mp tests.2
    refine ⟨sync.logged.trans (congrArg (_ + ·) eq),sync.closed.trans (congrArg (_ + ·) eq),?_,?_⟩
    · simp only [traffic]
      split
      · simp
      split <;> simp
    · rw [←eq]
      exact sync.clear

theorem service_tree (ok : (assembled radix other svc).Handles obj setup w device)
    (done : children (monitored (assembled radix other svc) obj setup w device)
      fuel depth (rootId s) start mem xs = some (Port.success,stop)) (c : Call α) :
    RawTree (monitored (assembled radix other svc) obj setup w device) fuel
      (Logged.effects obj setup w (emittedBy (assembled radix other svc) w))
      (.body (rootId s)) c start stop := by
  cases depth with
  | zero => contradiction
  | succ depth =>
    obtain ⟨post,frame⟩ := child_iff.mp done
    exact raw_tree (svc.boundary ok) ok (route_table radix other svc) frame
      (fun _ => (preserved_tag frame.returned).symm) (fun _ parent _ => parent) c

theorem service_count (ok : (assembled radix other svc).Handles obj setup w device)
    (done : children (monitored (assembled radix other svc) obj setup w device)
      fuel depth (rootId s) (decorate initial Book.empty) mem xs =
      some (Port.success,stop)) (c : Call α) :
    (watch stop).openings.length = 2 ∧ (watch stop).pending = [] ∧
      (written stop).closed.length = 2 ∧ (written stop).pending = [] := by
  have sync := (service_tree ok done c).sync
  rw [traffic_root] at sync
  exact ⟨sync.logged,(sync.clear (by decide)).1,sync.closed,(sync.clear (by decide)).2⟩

theorem service_pair (ok : (assembled radix other svc).Handles obj setup w device)
    (done : children (monitored (assembled radix other svc) obj setup w device)
      fuel depth (rootId s) (decorate initial Book.empty) mem xs =
      some (Port.success,stop)) (c : Call α) :
    ∃ first second us vs, watch stop = CallLog.pair first second us vs := by
  obtain ⟨qty,last,_⟩ := service_count ok done c
  generalize watch stop = log at *
  obtain ⟨regs,pending⟩ := log
  change regs.length = 2 at qty
  change pending = [] at last
  obtain ⟨⟨first,us⟩,⟨second,vs⟩,rfl⟩ := List.length_eq_two.mp qty
  exact ⟨first,second,us,vs,by cases last; rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
