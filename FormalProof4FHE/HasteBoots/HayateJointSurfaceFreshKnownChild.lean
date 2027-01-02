module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshKnownReply

@[expose] public section
/-! Keep the actual call receipt, nested frame, transcript window and session index together. -/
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
set_option maxHeartbeats 6600000
set_option maxRecDepth 64000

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
open HayateRustVerifiers (role)
open HayateRustEntry (Entry)
variable {b : Bool} {v : Entry} {parts : RoleTokens} {sites : RoleSites}
    {total : Nat} {frames : Fin total → Window} {r : GateWindows total}
    {z : Window} {track : Descent i j} {words : LookupTape}
variable {samples : FinalSamples} {suffix : List Token}
variable {cuts : LookupCuts α T}
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcRelocate (value push pop)
open Loop.Wiring.Prelude (ReadOnly okValue)
variable {compute : PairMethod} {num width : Nat} {tr pp : Addr} {out : Datum}
theorem Focus.child_receipt_at (source : ActionSource table obj setup w device) (f : Focus)
    (visit : VisitedFrame (monitored table obj setup w device) (decode table point) input
      fuel depth f.parent start mem xs post ans stop a path)
    (now : (written start).closed.length = n) :
    ∃ z p ev d m c qs,
      issued n start stop = Window.all z ∧
      f.Read (monitored table obj setup w device) (decode table point) input n z ∧
      Occurs path f.block p ∧ p.event = some ev ∧ (written p.start).closed.length = n ∧
      z.body = issued n p.start p.stop ∧
      VisitedFrame (monitored table obj setup w device) (decode table point) input
        fuel d f.child p.start ev.taken ev.request.values m ev.answer p.stop c qs := by
  let es := frameEvents (decode table point) f.parent a path
  let cut := cutCall f.letter es
  obtain ⟨loc,link,present,nz⟩ := f.certified
  have labels := calls_present (f.order (frame_control source.boundary visit)) present
  have valid : cut.Valid f.letter := by
    apply (cut_call (ids := []) (es := es) (l := f.letter) ?_).1
    rw [ite_eq_right nz]
    exact labels
  have eq : issued n start stop = (cut.window n).all :=
    (frame_output source.boundary source.ok source.routing visit n).trans
      (split_call n f.letter es)
  obtain ⟨q,seen,num,part⟩ := valid.event (cut_inside _ _) nz n
  rw [←num] at loc link
  obtain ⟨p,ev,d,m,qs,hit,event,_,info,child⟩ :=
    child_at_event source.boundary visit seen loc link
  have active := source.inner_time visit seen f.no_ports now
  rw [info] at active part
  exact ⟨cut.window n,p,ev,d,m,_,qs,eq,
    ⟨⟨_,_,_,_,_,_,_,_,_,_,visit,valid,rfl,eq.symm⟩,_,_,_,_,_,_,_,_,_,_,child,part⟩,
    hit,event,active,part,child⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
