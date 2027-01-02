module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrRequestsInstall

@[expose] public section
/-! A nonempty terminal message identifies the session of its own algebra frame. -/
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
variable {data : Bytes}
open HayateRustSource (count)
theorem ExtendsTape.support (later : ExtendsTape start stop)
    (same : (written stop).closed.length = (written start).closed.length)
    (sent : issued n start stop ≠ []) : (written start).closed.length = n := by
  have changed : session n (written stop) ≠ session n (written start) := by
    intro eq
    exact sent (by simp only [issued,eq,List.drop_length])
  rcases lt_trichotomy n (written start).closed.length with past | now | future
  · exact (changed (later.past n past)).elim
  · exact now.symm
  have next := same.trans_lt future
  exact (changed (by
    simp only [session,ite_eq_right (Ne.symm future.ne),ite_eq_right (Ne.symm next.ne),
      List.getElem?_eq_none next.le,List.getElem?_eq_none future.le])).elim

theorem LookupRole.current_of_linked (source : ActionSource table obj setup w device)
    (role₀ : LookupRole (monitored table obj setup w device) (decode table point)
      input b parts words)
    (sent : words.Linked data) :
    CurrentLookup (monitored table obj setup w device) (decode table point)
      input (sessionIndex b) words := by
  let i := algebraFor input.api.kind
  let n := sessionIndex b
  obtain ⟨_,_,_,_,_,⟨_,_,_,_,_,_,_,_,a,path,visit,rfl,valid,_⟩,rfl,_⟩ := role₀
  let es := frameEvents (decode table point) i a path
  refine ⟨_,_,_,_,_,_,_,_,a,path,visit,?_,rfl⟩
  obtain ⟨q,seen,_,printed⟩ := valid.2.2.2.1.event (lookup_members es).2.2.2.1 (by decide) n
  obtain ⟨values,stored⟩ := sent.terminal
  change (lookupCuts es).sources.tokens n = _ at stored
  have used : issued n q.data.start q.data.stop ≠ [] := by rw [←printed,stored]; simp
  have quiet : (traffic (.body i)).ports = 0 := by unfold i; cases input.api.kind <;> rfl
  have event := event_tree source.boundary source.ok source.routing visit.2.1
    visit.2.2.1 visit.2.2.2 seen
  have begin₀ := source.inner_time visit seen quiet rfl
  have advance := raw_across source.boundary visit.2.1.top visit.2.2.2 (decode table point) a
  have later := (extends_at advance seen fun _ h => (event_tree source.boundary source.ok
    source.routing visit.2.1 visit.2.2.1 visit.2.2.2 h).extendsTape).2
  have finish := (raw_tree source.boundary source.ok source.routing visit.2.1
    visit.2.2.1 point a).sync.closed
  rw [quiet,Nat.add_zero] at finish
  exact begin₀.symm.trans (event.extendsTape.support
    (le_antisymm (later.length.trans (finish.trans begin₀.symm).le) event.extendsTape.length) used)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
