module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPortOrigin

@[expose] public section
/-! A fresh register entry is witnessed by the actual deferred invocation in the frame issuing it. -/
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

theorem origin_leaf (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (visit : VisitedFrame (monitored table obj setup w device) (decode table point) input
      fuel depth i start mem xs post ans stop a path)
    (member : step₀ ∈ path)
    (hit : Tick.call ref true (markAt (decode table point) i a step₀) ∈
      step₀.notes i (markAt (decode table point) i a step₀))
    (dest : (site i ref).target = .foreign name) :
    Origins (PortOrigin (monitored table obj setup w device) (decode table point) input)
      step₀.start step₀.stop := by
  obtain ⟨pre,tail,pos⟩ := List.mem_iff_append.mp member
  have valid := (Loop.at_tail visit.2.2.2 pos).1
  have top := visit.2.1.top
  have action := leaf (point := point) (a := a) ok routing top valid hit dest
  by_cases pcs : name = verifyProjected
  · subst name
    simp only [Logged.effects,ite_true] at action
    have check := kind top valid hit dest
    have owner := marked valid top hit
    cases real : reference (siteHooks i step₀.number) with
    | none => simp [correctKind,real] at check
    | some other =>
      obtain rfl := active owner real
      obtain ⟨ev,event,run⟩ :=
        invoked (lib := monitored table obj setup w device) top valid hit real dest
      have here : port i step₀.number = true := by
        simp [correctKind,real] at check
        exact check.2
      refine new_origin action.2.1 ?_
      exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,ev,visit,member,here,event,run,rfl,rfl⟩
  simp only [Logged.effects,ite_eq_right pcs] at action
  obtain ⟨⟨_,_,_,_,same,_⟩,_⟩ := action
  intro j reg got
  exact Or.inl (by simpa only [portsOf,same,CallLog.issue] using got)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
