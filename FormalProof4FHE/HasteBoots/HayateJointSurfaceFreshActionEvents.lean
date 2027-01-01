module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshActionTree

@[expose] public section
/-! Reconstruct a tree of constrained commands for every reached frame from the Rust execution. -/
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

structure ActionSource (table : Router α T) (obj : Setup → Bool → Value α)
    (setup : Setup) (w : World) (device : Imports (Base T)) : Prop where
  boundary : Cells.Boundary (monitored table obj setup w device)
  ok : table.Handles obj setup w device
  routing : ∀ i j x m q, Routed i j (table.select i j x m q)
  rules : ActionRouter table

theorem ActionSource.actions (source : ActionSource table obj setup w device)
    (frame : Frame (monitored table obj setup w device) fuel depth i start mem xs post ans stop)
    (ret : passed i post)
    (trace : Execution (handler (monitored table obj setup w device) fuel depth)
      device.cleanup i post stop (some 0) (enter i mem xs) start path)
    (point : Decode α (State α T)) (a : Call α) (n : Nat) :
    issued n start stop = segmentTokens n (frameEvents (decode table point) i a path) ∧
    ActionEvents n i (frameEvents (decode table point) i a path) := by
  induction depth using Nat.strong_induction_on generalizing i start stop mem xs post ans path with
  | ind depth ih =>
    have across := raw_across source.boundary frame.top trace (decode table point) a
    have order := raw_order source.boundary frame ret trace
      (markAt (decode table point) i a) ⟨a,start,start⟩
    refine ⟨(emits_across (n := n) across fun _ h =>
      (event_tree source.boundary source.ok source.routing frame ret trace h).emits n).read,?_⟩
    intro q seen
    obtain ⟨p,member,ref,hit,letter,data⟩ := raw_source frame.top trace seen
    rw [order.passed q seen] at hit
    obtain ⟨pre,rest,pos⟩ := List.append_of_mem member
    have valid := (Loop.at_tail trace pos).1
    rw [letter,data]
    change ActionTree α T n i ref.letter (issued n p.start p.stop)
    cases dest : (site i ref).target with
    | foreign name =>
      exact .external (by rw [←(compiled_methods i).table];exact dest)
        (source.rules.foreign source.ok frame.top valid hit dest n)
    | body j =>
      obtain ⟨ev,d,childPost,_,_,eq,child,success⟩ := valid.nested frame.top dest hit
      obtain ⟨ps,childTrace,_⟩ := child.trace
      obtain ⟨sent,calls⟩ := ih d (by omega) child success childTrace
      rw [sent]
      exact .nested (by rw [←(compiled_methods i).table];exact dest)
        (action_control source.boundary child success childTrace _ _) calls

theorem ActionSource.reached (source : ActionSource table obj setup w device)
    (visit : VisitedFrame (monitored table obj setup w device) (decode table point)
      input fuel depth i start mem xs post ans stop a path) (n : Nat) :
    ActionEvents n i (frameEvents (decode table point) i a path) :=
  (source.actions visit.2.1 visit.2.2.1 visit.2.2.2 point a n).2

theorem ActionSource.tape (source : ActionSource table obj setup w device)
    (run : FrameTape (monitored table obj setup w device) (decode table point) input i n us) :
    ∃ es : List (Line α (State α T)), us = segmentTokens n es ∧
      Accepts (library i).code es ∧ ActionEvents n i es := by
  obtain ⟨_,_,_,_,_,_,_,_,a,path,visit,rfl⟩ := run
  exact ⟨_,frame_output source.boundary source.ok source.routing visit n,
    frame_control source.boundary visit,source.reached visit n⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
