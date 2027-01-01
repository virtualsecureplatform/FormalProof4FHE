module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshActionTracks

@[expose] public section
/-! Isolate direct point calls without discarding the surrounding parent commands. -/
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

set_option maxHeartbeats 24000000 in
theorem RecordedRole.known_frame (source : ActionSource table obj setup w device)
    (run : RecordedRole (monitored table obj setup w device) (decode table point) input false parts)
    (one : input.api.kind = .direct16) :
    FrameTape (monitored table obj setup w device) (decode table point) input 59 1 parts.digits := by
  obtain ⟨_,_,_,_,_,_,_,_,a,path,visit,valid,rfl⟩ := run
  rw [one] at visit valid ⊢
  let es := frameEvents (decode table point) (role false .direct16) a path
  have clean := (source.parent visit (by intro h; contradiction)).sections_clean
    (parent_sections false .direct16) .fused 1
  have live := (section_members (roleSites false .direct16) es).2.1
  obtain ⟨q,seen,num,eq⟩ := valid.2.1.event live (by decide) 1
  simp only [Sections.tokens,clean.known,List.nil_append]
  change FrameTape _ _ _ 59 1 ((sections (roleSites false .direct16) es).known.tokens 1)
  rw [eq]
  exact child_output (j := 92) source.boundary visit seen (by rw [num];decide +kernel)
    (by rw [num];rfl) _

set_option maxHeartbeats 24000000 in
theorem RecordedRole.acc_frame (source : ActionSource table obj setup w device)
    (run : RecordedRole (monitored table obj setup w device) (decode table point) input true parts)
    (one : input.api.kind = .direct16) (ver : Version) (k : Nat) :
    ∃ body post, parts.lead = body ++ post ∧ marks (secondary ver k) post = [] ∧
      FrameTape (monitored table obj setup w device) (decode table point) input 10 0 body := by
  obtain ⟨_,_,_,_,_,_,_,_,a,path,visit,valid,rfl⟩ := run
  rw [one] at visit valid ⊢
  let es := frameEvents (decode table point) (role true .direct16) a path
  have clean := (source.parent visit (by intro _ h; contradiction)).sections_clean
    (parent_sections true .direct16) ver k
  have live := (section_members (roleSites true .direct16) es).2.2.2.2.2.1
  obtain ⟨q,seen,num,eq⟩ := valid.2.2.2.2.2.1.event live (by decide) 0
  refine ⟨_,_,rfl,?_,?_⟩
  · split
    · exact clean.last
    rfl
  change FrameTape _ _ _ 10 0 ((sections (roleSites true .direct16) es).accumulator.tokens 0)
  rw [eq]
  exact child_output (j := 198) source.boundary visit seen (by rw [num]; decide +kernel)
    (by rw [num]; rfl) _

theorem clean_point {track : Descent i 51}
    (source : ActionSource table obj setup w device)
    (body : FrameTape (monitored table obj setup w device) (decode table point) input i n us)
    (ok : track.bounded .bindings = true)
    {before after : List Token}
    (left : marks (secondary ver k) before = []) (right : marks (secondary ver k) after = []) :
    ∃ z, PointRead (monitored table obj setup w device) (decode table point)
      input n (before ++ (us ++ after)) z ∧ z.Clean (secondary ver k) := by
  obtain ⟨y,eq,read⟩ := track.read source.boundary source.ok source.routing body
  obtain ⟨pre,post⟩ := read.clean source ok ver k
  let x : Window := ⟨before,us,after⟩
  exact ⟨x.inside y,⟨(Window.join (outer := x) eq).symm,read.body⟩,
    by simp [Window.Clean,Window.inside,x,marks_append,pre,post,left,right]⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
