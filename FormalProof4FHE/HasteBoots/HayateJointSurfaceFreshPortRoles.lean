module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPortClock

@[expose] public section
/-! Locate the rotation and switching calls by their actual log positions through all enclosing frames. -/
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

theorem reached_index (boundary : Cells.Boundary (monitored table obj setup w device))
    (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (empty : portsOf input.start = [])
    (reach : Reach (monitored table obj setup w device) point input i start mem xs ans stop a) :
    OnSchedule i start := by
  induction reach with
  | first =>
    intro _
    have zero := congrArg List.length empty
    simp only [portsOf,List.length_map,List.length_nil] at zero
    rw [zero]
    cases input.api <;> rfl
  | @child fuel depth i k x y mem post xs ans a ps p ref ev _ frame pass trace seen
      called link event ih =>
    have ordered := scheduled_call boundary ok routing frame pass trace ih seen called
    rw [link] at ordered
    exact fun h => (call_index ordered h).2

/-- The first call is in one of three rotation methods and the second
call is in one of the two switching methods. -/
def roleAt (n i : Nat) :=
  (n = 0 ∧ (i = 5 ∨ i = 6 ∨ i = 7)) ∨ (n = 1 ∧ (i = 19 ∨ i = 20))

theorem parent_role (which : parentPort i j lift = true) (slot : n = firstIndex i) :
    roleAt n i := by
  subst n
  cases lift <;> simp only [parentPort,Bool.false_eq_true,ite_false,ite_true,
    Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at which
  · rcases which with (((⟨rfl,_⟩ | ⟨rfl,_⟩) | ⟨rfl,_⟩) | ⟨rfl,_⟩) | ⟨rfl,_⟩ <;> unfold roleAt <;> decide
  · rcases which with (⟨rfl,_⟩ | ⟨rfl,_⟩) | ⟨rfl,_⟩ <;> unfold roleAt <;> decide

def RoleRead (lib : Imports (State α T)) (pick : Decode α (State α T))
    (input : Input α (State α T)) (n : Nat) (cells : PortCells) :=
  ∃ i fuel depth x mem xs post ans y a ps p ev m,
    VisitedFrame lib pick input fuel depth i x mem xs post ans y a ps ∧
    p ∈ ps ∧ FromCaller cells.layouts.isSome cells p ev i m ∧
    (portsOf p.start).length = n ∧ roleAt n i

theorem read_role (boundary : Cells.Boundary (monitored table obj setup w device))
    (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (empty : portsOf input.start = [])
    (origin : PortAt (monitored table obj setup w device) point input n ev)
    (read : portCells ev.taken ev.request.values = some cells) :
    RoleRead (monitored table obj setup w device) point input n cells := by
  obtain ⟨start,pos,i,fuel,depth,x,mem,xs,post,ans,y,a,ps,p,ev,m,visit,seen,rfl,
    call,ref,hit,link⟩ := origin.caller read
  obtain ⟨parent,frame,pass,trace⟩ := visit
  have clock := reached_index boundary ok routing empty parent
  have index := scheduled_call boundary ok routing frame pass trace clock seen hit
  rw [link] at index
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨parent,frame,pass,trace⟩,seen,call,pos,
    parent_role call.site ?_⟩
  simp only [portsOf,List.length_map] at pos
  exact pos.symm.trans (port_index index).2

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
