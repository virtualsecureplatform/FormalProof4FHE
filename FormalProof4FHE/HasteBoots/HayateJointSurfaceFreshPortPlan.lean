module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPortOrder

@[expose] public section
/-! Track the number of completed openings at every step of a successful Rust control path. -/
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

theorem ordered_calls (order : Follows plan lines) (seq : Across start lines stop)
    (checked : orderedPlan i (watch start).openings.length plan = true)
    (steps : ∀ e ∈ lines, (childTraffic i e.letter).Sync e.data.start e.data.stop) :
    ∀ e ∈ lines,
      atIndex i (watch e.data.start).openings.length ((library i).sites e.letter).target = true := by
  induction order generalizing start with
  | nil => exact fun e h => nomatch h
  | @repeatCall p ps l t x here tail ih =>
    cases seq
    have all := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (show (_ && _) = true from checked)).1).1
    have step := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all _ here)
    intro e member
    rcases List.mem_cons.mp member with rfl | mem
    · exact step.2
    refine ih (by assumption) ?_ (fun e h => steps e (List.mem_cons_of_mem _ h)) e mem
    rw [(steps _ List.mem_cons_self).logged,beq_iff_eq.mp step.1,Nat.add_zero]
    exact checked
  | @advance p ps l t x here tail ih =>
    cases seq
    rw [orderedPlan] at checked
    obtain ⟨all,more⟩ := Bool.and_eq_true_iff.mp checked
    have step := Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp all).2 _ here)
    intro e member
    rcases List.mem_cons.mp member with rfl | mem
    · exact step.2
    refine ih (by assumption) ?_ (fun e h => steps e (List.mem_cons_of_mem _ h)) e mem
    rw [(steps _ List.mem_cons_self).logged,beq_iff_eq.mp step.1]
    exact more

theorem raw_seen (member : p ∈ ps)
    (hit : Tick.call ref true (markAt pick i a p) ∈ p.notes i (markAt pick i a p)) :
    ⟨ref.letter,true,markAt pick i a p⟩ ∈ events (journal i (markAt pick i a) ps) :=
  List.mem_flatMap.mpr ⟨_,List.mem_flatMap.mpr ⟨p,member,hit⟩,List.mem_singleton_self _⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
