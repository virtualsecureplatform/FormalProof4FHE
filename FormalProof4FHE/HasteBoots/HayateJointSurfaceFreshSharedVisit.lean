module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshSharedSites

@[expose] public section
/-! Recover the two fold calls and their undivided transcript segment from a recorded role. -/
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
set_option maxHeartbeats 9000000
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
open HayateRustRoles (singleGate)
theorem RecordedRole.fold_visit (source : ActionSource table obj setup w device)
    (init : Started input)
    (many : input.api.kind ≠ .direct16)
    (lifted : b = true → input.api.kind = .general17 →
      PrefixRoute (monitored table obj setup w device) (decode table point) input)
    (run : RecordedRole (monitored table obj setup w device) (decode table point) input b parts) :
    FoldVisit (monitored table obj setup w device) (decode table point) input
      (foldSite b input.api.kind) parts.shared := by
  obtain ⟨_,_,start,_,_,_,_,_,a,path,visit,valid,rfl⟩ := run
  let v := input.api.kind
  let es := frameEvents (decode table point) (role b v) a path
  have quiet₀ := (source.parent visit lifted).silent_product
    (parent_sections b v) (product_silent b v many)
  have live := section_members (roleSites b v) es
  obtain ⟨early,loc,link,late,loc₂,link₂⟩ := fold_locations b v many
  obtain ⟨q,seen,num,part⟩ := valid.2.2.1.event live.2.2.1 early (sessionIndex b)
  obtain ⟨r,seen₂,num₂,part₂⟩ := valid.2.2.2.1.event live.2.2.2.1 late (sessionIndex b)
  have active := source.role_time init visit seen (by
    rw [num]
    exact List.mem_filter.mpr ⟨by simp,bne_iff_ne.mpr early⟩)
  have active₂ := source.role_time init visit seen₂ (by
    rw [num₂]
    exact List.mem_filter.mpr ⟨by simp,bne_iff_ne.mpr late⟩)
  rw [←num] at loc link
  rw [←num₂] at loc₂ link₂
  obtain ⟨p,ev,d,m,qs,hit,event,_,info,child⟩ := child_at_event source.boundary visit seen loc link
  obtain ⟨p',ev',d',m',qs',hit',event',_,info',child'⟩ :=
    child_at_event source.boundary visit seen₂ loc₂ link₂
  rw [info] at active part
  rw [info'] at active₂ part₂
  obtain ⟨name,main⟩ := fold_parent b input.api.kind many
  rw [name] at visit
  refine ⟨_,_,_,_,_,_,_,_,_,_,p,p',ev,ev',_,_,_,_,visit,hit,event,hit',event',
    child.2.1,child'.2.1,child'.2.2.1,?_,?_,?_⟩
  · rw [←main];exact active
  · rw [←main];exact active₂
  rw [Sections.shared_calls _ quiet₀,part,part₂,←main]
  rfl

theorem SessionRole.fold_visit (source : ActionSource table obj setup w device)
    (init : Started input) (many : input.api.kind ≠ .direct16)
    (lifted : b = true → input.api.kind = .general17 →
      PrefixRoute (monitored table obj setup w device) (decode table point) input)
    (run : SessionRole (monitored table obj setup w device) (decode table point) input b parts) :
    FoldVisit (monitored table obj setup w device) (decode table point) input
      (foldSite b input.api.kind) parts.shared := by
  obtain ⟨_,_,_,_,read,_,_,_,rfl⟩ := run
  cases read with
  | singleRotation one _ _ _ | singleKey one _ _ _ => contradiction
  | fused _ raw | prefixed _ raw _ | batchKey _ raw =>
    have seen := raw.fold_visit source init many lifted
    exact seen

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
