module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshActionCuts

@[expose] public section
/-! Transfer prefix and suffix guarantees through nested calls at their recorded positions. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

open HayateRustCalls (Call Value Target)
open HayateRustMir (events Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open HayateRustFlow (Follows Event Plan Stage)
open HayateRustRun (Line Across Effects)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open HayateRustTokens (Token)

noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
open Erasure (Base State watch written)
open Logged (Router)
variable {α T : Type} {i j n k l fuel depth : Nat} {a c : Call α}
    {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop mid : State α T}
    {target : Target} {name : String} {em : Emission α (Base T)}
    {ts es : List (Line α (State α T))} {q : Line α (State α T)}
    {machine : Imports (State α T)} {us vs : List Token}
variable {point : Decode α (State α T)} {input : Input α (State α T)}
    {path : List (Passage (State α T))} {p : Passage (State α T)} {ref : SiteRef}
    {mem post : Heap} {xs : List Datum} {ans : Reply} {ev : Receipt}
open HayateRustSeries (flatten)
open HayateRustCalls (Site Expr)
open HayateLocations (Version)
open NativeTranscript (utf8)
open Wire (Bytes)
open Caller.Messages (mark marks marks_append parentTokens parent_append Gap)
open Caller.Accounting (spent spent_append)
open HayateParentBytes (secondary)
open HayateRustUllbcCall (Request)
open Logged (Script Op)
open Cells (Choice Services)
variable {tags : List Bytes} {u v₀ : Base T} {mode : Logged.Method α T}
    {req : Request} {svc : Services α T} {tagged : Erasure.Note α}
    {radix : Loop.Wiring.Prelude.Radix} {other : Loop.Wiring.Prelude.Other}
    {ver : Version} {label payload : Bytes} {term : Token}
    {code : Script (Reply × T)}
variable {rule : ActionRule} {choice : Choice α T i j mem req}
    {D : Type} {init last : HayateFlow.Cursor} {result : D}
open Erasure (after instrument project)
variable {D₀ : Type} {data : D₀} {flag : Bool}
    {span : HayateRustRun.Span α (State α T)} {mark₀ : D₀}
variable {g : Visitor} {plan : HayateRustFlow.Plan} {stage : Stage}
    {f : Focus} {inner outer part : Window}
    {ps : List (Passage (State α T))}
open HayateRustFlow (Accepts)
variable {level : Extent} {key : String} {rest pre tail : List (Line α (State α T))}
    {cut : Cut α T} {test : Nat → Bool}

theorem Focus.Read.actions (source : ActionSource table obj setup w device)
    (read : f.Read (monitored table obj setup w device) (decode table point) input n part) :
    ∃ es : List (Line α (State α T)), ActionPath n f.parent f.orderPlan es ∧
      part = (cutCall f.letter es).window n := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,visit,_,eq,_⟩ := read.parentFrame
  exact ⟨_,⟨f.order (frame_control source.boundary visit),source.reached visit n⟩,eq⟩

def Focus.beforeOK (level : Extent) (f : Focus) :=
  beforeAll f.letter (level.siteOK f.parent) f.orderPlan

def Focus.afterOK (level : Extent) (f : Focus) :=
  afterAll f.letter (level.siteOK f.parent) f.orderPlan

theorem Focus.Read.before (source : ActionSource table obj setup w device)
    (read : f.Read (monitored table obj setup w device) (decode table point) input n part)
    (ok : f.beforeOK level = true) (ver : Version) (k : Nat) :
    level.Effect (secondary ver k) part.before := by
  obtain ⟨es,path,rfl⟩ := read.actions source
  exact path.before ok ver k

theorem Focus.Read.after (source : ActionSource table obj setup w device)
    (read : f.Read (monitored table obj setup w device) (decode table point) input n part)
    (ok : f.afterOK level = true) (ver : Version) (k : Nat) :
    level.Effect (secondary ver k) part.after := by
  obtain ⟨es,path,rfl⟩ := read.actions source
  exact path.after ok f.certified.2.2.2 ver k

def Descent.checks (test : Focus → Bool) : {i j : Nat} → Descent i j → Bool
  | _,_,.self _ => true
  | _,_,.next f rest => test f && checks test rest

variable {track : Descent i j}

theorem Descent.Reached.before (source : ActionSource table obj setup w device)
    (seen : Reached (monitored table obj setup w device) (decode table point)
      input n track part)
    (valid : track.checks (Focus.beforeOK level) = true) (ver : Version) (k : Nat) :
    level.Effect (secondary ver k) part.before := by
  induction track generalizing part with
  | self => rw [seen.1]; exact level.nil _
  | next _ _ ih =>
    obtain ⟨x,y,one,two,_,rfl⟩ := seen
    obtain ⟨outer,inner⟩ := Bool.and_eq_true_iff.mp valid
    exact (one.before source outer ver k).join (ih two inner)

theorem Descent.Reached.after (source : ActionSource table obj setup w device)
    (seen : Reached (monitored table obj setup w device) (decode table point)
      input n track part)
    (valid : track.checks (Focus.afterOK level) = true) (ver : Version) (k : Nat) :
    level.Effect (secondary ver k) part.after := by
  induction track generalizing part with
  | self => rw [seen.2.1]; exact level.nil _
  | next _ _ ih =>
    obtain ⟨x,y,one,two,_,rfl⟩ := seen
    obtain ⟨outer,inner⟩ := Bool.and_eq_true_iff.mp valid
    exact (ih two inner).join (one.after source outer ver k)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
