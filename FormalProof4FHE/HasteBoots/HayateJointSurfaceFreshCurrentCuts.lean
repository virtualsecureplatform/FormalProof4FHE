module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCurrentCall

@[expose] public section
/-! Identify every GKR subcall in the current session, including the terminal source write. -/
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

theorem current_cut (source : ActionSource table obj setup w device)
    (visit : VisitedFrame (monitored table obj setup w device) (decode table point)
      input fuel depth i start mem xs post ans stop a path)
    (quiet : (traffic (.body i)).ports = 0) (now : (written start).closed.length = n)
    (found : cut.Inside (frameEvents (decode table point) i a path))
    (valid : cut.Valid l) (nz : l ≠ 0)
    (loc : Located i l j) (link : ((library i).sites l).target = .body k) :
    CurrentFrame (monitored table obj setup w device) (decode table point)
      input k n (cut.tokens n) := by
  obtain ⟨q,seen,num,eq⟩ := valid.event found nz n
  rw [eq]
  rw [←num] at loc link
  exact current_child source.boundary visit seen loc link (source.inner_time visit seen quiet now)

structure LookupTape.Current (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (n : Nat) (t : LookupTape) : Prop where
  child : CurrentFrame machine point input 67 n t.beginChild
  products : CurrentFrame machine point input 68 n t.requests
  top : CurrentFrame machine point input 69 n t.top
  terminal : CurrentCall machine point input (algebraFor input.api.kind) 221 n t.sources
  finish : CurrentFrame machine point input 71 n t.close

set_option maxHeartbeats 32000000 in
theorem CurrentLookup.calls (source : ActionSource table obj setup w device)
    (run : CurrentLookup (monitored table obj setup w device) (decode table point) input n words) :
    LookupTape.Current (monitored table obj setup w device) (decode table point) input n words := by
  obtain ⟨_,_,_,_,_,_,_,_,a,path,visit,now,rfl⟩ := run
  let i := algebraFor input.api.kind
  let es := frameEvents (decode table point) i a path
  have order := (library _).certified (frame_control source.boundary visit)
  have ⟨child,products,top,terminal,close⟩ := lookup_members es
  obtain ⟨opened,first,tree,endStep,closed⟩ := lookup_cuts (v := input.api.kind) order
  have quiet : (traffic (.body i)).ports = 0 := by unfold i; cases input.api.kind <;> rfl
  have message : CurrentCall (monitored table obj setup w device) (decode table point) input i
      221 n ((lookupCuts es).sources.tokens n) := by
    obtain ⟨q,seen,num,eq⟩ := endStep.event terminal (by decide) n
    rw [eq]
    refine current_foreign (name := "helper::transcript::impl::append_message") visit seen
      ?_ ?_ ?_ (source.inner_time visit seen quiet now)
    all_goals try rw [num]
    all_goals unfold i
    all_goals cases input.api.kind <;> first | rfl | decide +kernel
  refine ⟨current_cut (j := 88) source visit quiet now child opened (by decide) ?_ ?_,
    current_cut (j := 94) source visit quiet now products first (by decide) ?_ ?_,
    current_cut (j := 104) source visit quiet now top tree (by decide) ?_ ?_,message,
    current_cut (j := 223) source visit quiet now close closed (by decide) ?_ ?_⟩
  all_goals cases input.api.kind <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
