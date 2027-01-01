module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshActionServices

@[expose] public section
/-! Recover permitted operations at the exact reached Rust block, including silent and deferred calls. -/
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

theorem approved_response (allowed : ActionMethod i j mode)
    (reply : mode.Responds obj setup w (project start) ans u tagged) (n : Nat) :
    (serviceRule i j).Accepts (issued n start (after start u tagged)) := by
  cases reply with
  | @script code res state y ts xs run =>
    have result := ActionRule.Approves.accepts (rule := serviceRule i j) allowed run
    have emitted : Emits n start (after start (y,state) (.ordinary xs ts))
        (if n = (written start).closed.length then ts else []) :=
      session_issue n (written start) ts
    rw [emitted.read]
    split
    · exact result
    exact trivial
  | @pcs b ver k goal task op f args =>
    have emitted : Emits n start (after start f.stop (.opening args)) [] := by
      change session n (written start).enter = _
      rw [session_enter,List.append_nil]
    rw [emitted.read]
    exact trivial

theorem ActionRouter.selected (rules : ActionRouter table)
    (ok : table.Handles obj setup w device)
    (run : (monitored table obj setup w device).foreign i j start mem req = some (ans,stop))
    (n : Nat) : (serviceRule i j).Accepts (issued n start stop) := by
  obtain ⟨⟨r,next⟩,called,eq⟩ := Option.map_eq_some_iff.mp run
  cases eq
  obtain ⟨tag,ret⟩ := ok.response _ _ _ _ _ _ _ called
  simp only [Router.note,Logged.Method.run_iff.mpr ret]
  exact approved_response (rules ..) ret n

theorem ActionRouter.foreign (rules : ActionRouter table)
    (ok : table.Handles obj setup w device) (top : i < count)
    (valid : p.Valid (handler (monitored table obj setup w device) fuel depth) device.cleanup i)
    (hit : Tick.call ref flag data ∈ p.notes i mark₀)
    (dest : (site i ref).target = .foreign name) (n : Nat) :
    (actionRule i ref.letter).Accepts (issued n p.start p.stop) := by
  have owner := marked valid top hit
  cases real : reference (siteHooks i p.number) with
  | none =>
    rw [no_io valid top owner real,(Emits.nil n _).read]
    exact trivial
  | some other =>
    obtain rfl := active owner real
    obtain ⟨ev,_,run⟩ :=
      invoked (lib := monitored table obj setup w device) top valid hit real dest
    rw [←service_action real]
    exact rules.selected ok run n

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
