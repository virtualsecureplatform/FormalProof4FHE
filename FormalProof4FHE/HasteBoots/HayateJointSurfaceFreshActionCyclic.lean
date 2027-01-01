module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshActionPoints

@[expose] public section
/-! Identify the accumulator subcall exactly after the silent public-input and borrow operations. -/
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

theorem rotation_prefix (path : ActionPath n 50 Caller.rotationStep.transcript es) :
    (cutCall 2 es).before n = (cutCall 1 es).tokens n := by
  have quiet : (cutCall 1 es).before n = [] :=
    path.before (level := .silent) (by decide +kernel) .fused 1
  obtain ⟨_,_,one,steps⟩ := fixed_next (l := 3) (plan := Caller.rotationStep.transcript.drop 1)
    path.order
  obtain ⟨_,_,two,steps⟩ := fixed_next (l := 4) (plan := Caller.rotationStep.transcript.drop 2) steps
  obtain ⟨_,_,three,steps⟩ :=
    fixed_next (l := 1) (plan := Caller.rotationStep.transcript.drop 3) steps
  obtain ⟨_,_,four,_⟩ :=
    fixed_next (l := 2) (plan := Caller.rotationStep.transcript.drop 4) steps
  have parts : (cutCall 2 es).before n =
      (cutCall 1 es).before n ++ (cutCall 1 es).tokens n := by
    rw [one,two,three,four]
    simp [cutCall,findCall,Cut.tokens,Cut.before,segmentTokens,List.append_assoc]
  rw [parts,quiet,List.nil_append]

theorem Focus.Read.accumulator (source : ActionSource table obj setup w device)
    (run : Focus.Read (monitored table obj setup w device) (decode table point)
      input .rotation n z) :
    FrameTape (monitored table obj setup w device) (decode table point) input 10 n z.before := by
  obtain ⟨_,_,_,_,_,_,_,_,a,path,visit,_,rfl,_⟩ := run.parentFrame
  let es := frameEvents (decode table point) Focus.rotation.parent a path
  have steps : ActionPath n 50 Caller.rotationStep.transcript es :=
    ⟨Focus.rotation.order (frame_control source.boundary visit),source.reached visit n⟩
  have seen : LabelsIn [1] es := calls_present steps.order (by decide +kernel)
  have valid : (cutCall 1 es).Valid 1 :=
    (cut_call (ids := []) (l := 1) (es := es) seen).1
  obtain ⟨q,here,num,eq⟩ := valid.event (cut_inside _ _) (by decide) n
  change FrameTape _ _ _ 10 n ((cutCall 2 es).before n)
  rw [rotation_prefix steps,eq]
  exact child_output (j := Focus.cyclic.block) source.boundary visit here
    (by rw [num]; exact Focus.cyclic.certified.1)
    (by rw [num]; exact Focus.cyclic.certified.2.1) _

theorem Visitor.Sequence.clean_query (source : ActionSource table obj setup w device)
    (seq : Sequence (monitored table obj setup w device) (decode table point)
      input .rotation 0 total us frames) (i : Fin total) (ver : Version) (k : Nat) :
    ∃ z, PointRead (monitored table obj setup w device) (decode table point)
      input 0 (frames i).before z ∧ z.Clean (secondary ver k) := by
  have seen := seq.read i
  change Descent.Reached _ _ _ 0 (.next .rotation monoTrack) _ at seen
  obtain ⟨x,y,first,second,_,eq⟩ := seen
  have after := (second.clean source reader_tracks.1 ver k).1
  have point := first.accumulator source
  rw [eq,Window.inside]
  exact clean_point (track := cyclicTrack) (before := []) source point reader_tracks.2.2.1 rfl after

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
