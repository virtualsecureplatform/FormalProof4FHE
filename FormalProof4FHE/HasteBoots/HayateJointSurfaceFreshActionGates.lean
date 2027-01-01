module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshActionCyclic

@[expose] public section
/-! Produce reached point and product windows with all their padding checks for every gate index. -/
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

theorem SessionRole.clean_rotation (source : ActionSource table obj setup w device)
    (run : SessionRole (monitored table obj setup w device) (decode table point)
      input true parts) (direct : input.api.kind = .direct16) (ver : Version) (k : Nat) :
    ∃ z, PointRead (monitored table obj setup w device) (decode table point)
      input 0 parts.lead z ∧ z.Clean (secondary ver k) := by
  obtain ⟨_,_,_,_,read,_,_,_,rfl⟩ := run
  cases read with
  | @singleRotation p x y _ raw _ last =>
    obtain ⟨body,post,eq,tail,actual⟩ := raw.acc_frame source direct ver k
    have pre := (last.2.clean source reader_tracks.1 ver k).1
    change ∃ z, PointRead _ _ _ 0 (p.lead ++ y.before) z ∧ _
    rw [eq,List.append_assoc]
    exact clean_point (track := cyclicTrack) (before := []) (after := post ++ y.before)
      source actual reader_tracks.2.2.1 rfl (by rw [marks_append,tail,pre]; rfl)
  | fused eq => rw [direct] at eq; contradiction
  | prefixed eq => rw [direct] at eq; contradiction

theorem SessionRole.clean_known (source : ActionSource table obj setup w device)
    (run : SessionRole (monitored table obj setup w device) (decode table point)
      input false parts) (direct : input.api.kind = .direct16) (ver : Version) (k : Nat) :
    ∃ z, PointRead (monitored table obj setup w device) (decode table point)
      input 1 parts.digits z ∧ z.Clean (secondary ver k) := by
  obtain ⟨_,_,_,_,read,_,_,_,rfl⟩ := run
  cases read with
  | @singleKey p _ _ raw _ _ =>
    obtain ⟨z,eq,seen⟩ := inputTrack.read source.boundary source.ok source.routing
      (raw.known_frame source direct)
    exact ⟨z,⟨eq,seen.body⟩,seen.clean source reader_tracks.2.2.2 ver k⟩
  | batchKey => contradiction

def GateWindows.Clean (ver : Version) (r : GateWindows total) :=
  ∀ i, (r.queries i).Clean (secondary ver total) ∧
    marks (secondary ver total) (r.products i).after = []

theorem RotationFrames.clean (source : ActionSource table obj setup w device)
    (run : SessionRole (monitored table obj setup w device) (decode table point)
      input true parts)
    (frames : RotationFrames (monitored table obj setup w device) (decode table point)
      input parts r) (ver : Version) :
    ∃ rs : GateWindows total, RotationFrames (monitored table obj setup w device)
      (decode table point) input parts rs ∧ rs.Clean ver := by
  cases frames with
  | direct direct _ zero =>
    obtain ⟨z,one,pad⟩ := run.clean_rotation source direct ver 1
    exact ⟨_,.direct direct one zero,fun _ => ⟨pad,rfl⟩⟩
  | @fused _ r kind _ seq =>
    choose points calls clean using fun i => seq.clean_query source i ver total
    refine ⟨⟨points,r.products⟩,.fused kind calls seq,fun i => ⟨clean i,?_⟩⟩
    exact (seq.read i).after source callback_tracks.2.1 ver total

theorem SwitchFrames.clean (source : ActionSource table obj setup w device)
    (run : SessionRole (monitored table obj setup w device) (decode table point)
      input false parts)
    (frames : SwitchFrames (monitored table obj setup w device) (decode table point)
      input parts r) (ver : Version) :
    ∃ rs : GateWindows total, SwitchFrames (monitored table obj setup w device)
      (decode table point) input parts rs ∧ rs.Clean ver := by
  cases frames with
  | direct direct _ zero =>
    obtain ⟨z,one,pad⟩ := run.clean_known source direct ver 1
    exact ⟨_,.direct direct one zero,fun _ => ⟨pad,rfl⟩⟩
  | @batch _ r kind known steps =>
    exact ⟨r,.batch kind known steps,fun i =>
      ⟨(known.read i).clean source callback_tracks.1 ver total,
        ((steps.read i).clean source callback_tracks.2.2 ver total).2⟩⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
