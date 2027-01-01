module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCurrentLookup

@[expose] public section
/-! Recover a reached foreign call, including its arguments, reply and current transcript. -/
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
open HayateRustVerifiers (role)
open HayateRustEntry (Entry)
variable {b : Bool} {v : Entry} {parts : RoleTokens} {sites : RoleSites}
    {total : Nat} {frames : Fin total → Window} {r : GateWindows total}
    {z : Window} {track : Descent i j} {words : LookupTape}
variable {samples : FinalSamples} {suffix : List Token}
variable {cuts : LookupCuts α T}

def CurrentCall (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (i j n : Nat) (us : List Token) :=
  ∃ fuel depth start mem xs post ans stop a path p ev,
    VisitedFrame machine point input fuel depth i start mem xs post ans stop a path ∧
    Occurs path j p ∧ p.event = some ev ∧
    machine.foreign i j p.start ev.taken ev.request = some (ev.answer,p.stop) ∧
    (written p.start).closed.length = n ∧ us = issued n p.start p.stop

theorem current_foreign
    (visit : VisitedFrame machine point input fuel depth i start mem xs post ans stop a path)
    (seen : q ∈ frameEvents point i a path)
    (loc : Located i q.letter j)
    (real : reference (siteHooks i j) ≠ none)
    (link : ((library i).sites q.letter).target = .foreign name)
    (now : (written q.data.start).closed.length = n) :
    CurrentCall machine point input i j n (issued n q.data.start q.data.stop) := by
  have top := visit.2.1.top
  have trace := visit.2.2.2
  obtain ⟨p,member,ref,hit,letter,data⟩ := raw_source top trace seen
  obtain ⟨_,_,eq⟩ := List.mem_iff_append.mp member
  have valid := (Loop.at_tail trace eq).1
  rw [letter] at loc link
  have pc := located_note valid top loc hit
  obtain ⟨actual,activeAt⟩ := Option.ne_none_iff_exists'.mp real
  rw [←pc] at activeAt
  obtain rfl := active (marked valid top hit) activeAt
  have dest : (site i actual).target = .foreign name := by
    rw [site,(compiled_methods i).table,link]
  obtain ⟨ev,event,sent⟩ := invoked top valid hit activeAt dest
  rw [pc] at sent
  rw [data] at now ⊢
  exact ⟨_,_,_,_,_,_,_,_,_,_,p,ev,visit,⟨member,pc⟩,event,sent,now,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
