module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshQueryValues

@[expose] public section
/-! Recover the unique query, its exact current-session window and its successful digit-check path from the recorded switch role. -/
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
open NativeRootMessage (Digest)
open HayateRustRoles (singleGate)
variable {solo : Bool} {fields₀ : HeaderData} {packet : Datum} {digits : List Datum}
    {dims : Dimensions} {test₀ : DigitTest} {ids : Fin 4 → Digest}
    {safe : ReadOnly machine}
def QueryVisit (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (solo : Bool) (ops : List Token) :=
  ∃ fuel depth start mem xs post ans stop a path p ev d m c qs early last,
    VisitedFrame machine point input fuel depth (endpointMethod solo) start mem xs post ans stop a path ∧
    Occurs path (queryBlock solo) p ∧ p.event = some ev ∧
    Occurs path (prepareDigitPC solo) early ∧
    QueryRoute machine solo (enter (endpointMethod solo) mem xs) p early.mem last ∧
    (written p.start).closed.length = 1 ∧ ops = issued 1 p.start p.stop ∧
    VisitedFrame machine point input fuel d (queryChild solo) p.start ev.taken
      ev.request.values m ev.answer p.stop c qs

set_option maxHeartbeats 52000000 in
theorem query_location (v : Entry) :
    Located (role false v) (roleSites false v).known (queryBlock (singleGate v)) ∧
      ((library (role false v)).sites (roleSites false v).known).target =
        .body (queryChild (singleGate v)) := by
  cases v <;> exact ⟨by decide +kernel,rfl⟩

theorem RecordedRole.query_visit (source : ActionSource table obj setup w device)
    (init : Started input)
    (role₀ : RecordedRole (monitored table obj setup w device) (decode table point) input false parts) :
    QueryVisit (monitored table obj setup w device) (decode table point) input
      (singleGate input.api.kind) parts.digits := by
  obtain ⟨_,_,start,_,_,_,_,_,a,path,visit,valid,rfl⟩ := role₀
  let v := input.api.kind
  let es := frameEvents (decode table point) (role false v) a path
  have clean := (source.parent visit (by intro h; contradiction)).sections_clean
    (parent_sections false input.api.kind) .fused 1
  have live := section_members (roleSites false v) es
  have known : (roleSites false v).known ≠ 0 := by cases v <;> decide
  have lookup : (roleSites false v).lookup ≠ 0 := by cases v <;> decide
  obtain ⟨q,seen,num,part⟩ := valid.2.1.event live.2.1 known 1
  obtain ⟨r,seen₂,num₂,_⟩ := valid.2.2.2.2.1.event live.2.2.2.2.1 lookup 1
  have active := source.role_time init visit seen (by
    rw [num]
    exact List.mem_filter.mpr ⟨by simp,bne_iff_ne.mpr known⟩)
  obtain ⟨loc,link⟩ := query_location v
  obtain ⟨loc₂,link₂⟩ := lookup_target false v
  rw [←num] at loc link
  rw [←num₂] at loc₂ link₂
  obtain ⟨p,ev,d,m,qs,hit,event,_,info,child⟩ := child_at_event source.boundary visit seen loc link
  obtain ⟨p',_,_,_,_,later,_⟩ := child_at_event source.boundary visit seen₂ loc₂ link₂
  rw [info] at active part
  have name : role false input.api.kind = endpointMethod (singleGate v) := by
    change role false v = _
    cases v <;> rfl
  have site : lookupBlock false v = keyLookupPC (singleGate v) := by cases v <;> rfl
  rw [site] at later
  rw [name] at visit
  obtain ⟨early,m₂,prior,route⟩ := query_route visit.2.2.2 hit later
  refine ⟨_,_,_,_,_,_,_,_,_,_,p,ev,d,m,_,qs,early,m₂,visit,hit,event,prior,route,active,?_,child⟩
  simp only [Sections.tokens,clean.known,List.nil_append]
  exact part

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
