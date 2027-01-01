module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCurrentEvents

@[expose] public section
/-! Attach a frame and its port index to the lookup output of each recorded role. -/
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

def CurrentFrame (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (i n : Nat) (us : List Token) :=
  ∃ fuel depth start mem xs post ans stop a path,
    VisitedFrame machine point input fuel depth i start mem xs post ans stop a path ∧
    (written start).closed.length = n ∧ us = issued n start stop

theorem CurrentFrame.tape (seen : CurrentFrame machine point input i n us) :
    FrameTape machine point input i n us := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,visit,_,rfl⟩ := seen
  exact ⟨_,_,_,_,_,_,_,_,_,_,visit,rfl⟩

theorem current_child (boundary : Cells.Boundary machine)
    (visit : VisitedFrame machine point input fuel depth i start mem xs post ans stop a path)
    (seen : q ∈ frameEvents point i a path)
    (loc : Located i q.letter j)
    (link : ((library i).sites q.letter).target = .body k)
    (now : (written q.data.start).closed.length = n) :
    CurrentFrame machine point input k n (issued n q.data.start q.data.stop) := by
  obtain ⟨_,_,_,_,_,_,_,_,eq,child⟩ := child_at_event boundary visit seen loc link
  rw [eq] at now ⊢
  exact ⟨_,_,_,_,_,_,_,_,_,_,child,now,rfl⟩

theorem RecordedRole.current_lookup (source : ActionSource table obj setup w device)
    (init : Started input)
    (run : RecordedRole (monitored table obj setup w device) (decode table point) input b parts) :
    CurrentFrame (monitored table obj setup w device) (decode table point)
      input (lookupWrapper b input.api.kind) (sessionIndex b) parts.lookup := by
  obtain ⟨_,_,_,_,_,_,_,_,a,path,visit,valid,rfl⟩ := run
  let v := input.api.kind
  let es := frameEvents (decode table point) (role b v) a path
  have live := (section_members (roleSites b v) es).2.2.2.2.1
  have nz : (roleSites b v).lookup ≠ 0 := by cases b <;> cases v <;> decide
  obtain ⟨q,seen,num,eq⟩ := valid.2.2.2.2.1.event live nz (sessionIndex b)
  change CurrentFrame _ _ _ _ _ ((sections (roleSites b v) es).lookup.tokens (sessionIndex b))
  rw [eq]
  have ⟨loc,link⟩ := lookup_target b v
  have hit : q.letter ∈ (roleSites b v).labels := by
    rw [num]
    exact List.mem_filter.mpr ⟨by simp [v],bne_iff_ne.mpr nz⟩
  rw [←num] at loc link
  exact current_child source.boundary visit seen loc link (source.role_time init visit seen hit)

theorem ReaderRole.current_lookup (source : ActionSource table obj setup w device)
    (init : Started input)
    (run : ReaderRole (monitored table obj setup w device) (decode table point) input b parts) :
    CurrentFrame (monitored table obj setup w device) (decode table point)
      input (lookupWrapper b input.api.kind) (sessionIndex b) parts.lookup := by
  cases run with
  | singleRotation _ raw | singleKey _ raw | fused _ raw | prefixed _ raw | batchKey _ raw =>
    have live := raw.current_lookup source init
    exact live

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
