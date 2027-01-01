module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshActionForeign

@[expose] public section
/-! Keep the caller and exact call label throughout the tree of actual session operations. -/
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

/-- Every private node retains the accepted control path. Each leaf
uses the rule of this particular site in its caller. -/
inductive ActionTree (α T : Type) (n : Nat) : Nat → Nat → List Token → Prop
  | external {i l : Nat} {name : String} {us : List Token}
      (dest : ((library i).sites l).target = .foreign name)
      (ok : (actionRule i l).Accepts us) : ActionTree α T n i l us
  | nested {i l j : Nat} {es : List (Line α (State α T))}
      (dest : ((library i).sites l).target = .body j)
      (path : Accepts (library j).code es)
      (calls : ∀ e ∈ es, ActionTree α T n j e.letter (issued n e.data.start e.data.stop)) :
      ActionTree α T n i l (segmentTokens n es)

def ActionEvents (n i : Nat) (ts : List (Line α (State α T))) :=
  ∀ q ∈ ts, ActionTree α T n i q.letter (issued n q.data.start q.data.stop)

theorem ActionEvents.restrict (events : ActionEvents n i ts) (sub : ∀ q ∈ es, q ∈ ts) :
    ActionEvents n i es := fun q h => events q (sub q h)

theorem ActionTree.at_foreign (tree : ActionTree α T n i l us)
    (dest : ((library i).sites l).target = .foreign name) : (actionRule i l).Accepts us := by
  cases tree with
  | external _ ok => exact ok
  | nested other => rw [dest] at other; contradiction

theorem ActionTree.at_body (tree : ActionTree α T n i l us)
    (dest : ((library i).sites l).target = .body j) :
    ∃ es : List (Line α (State α T)), us = segmentTokens n es ∧
      Accepts (library j).code es ∧ ActionEvents n j es := by
  cases tree with
  | external other => rw [dest] at other; contradiction
  | nested link path calls =>
    rw [dest] at link
    cases link
    exact ⟨_,rfl,path,calls⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
