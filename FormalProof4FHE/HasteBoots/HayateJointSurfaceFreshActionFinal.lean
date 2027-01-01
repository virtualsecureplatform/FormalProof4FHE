module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshActionRemainder

@[expose] public section
/-! Show that the lifted final accumulator window has no extra challenge before or after its two reads. -/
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

def finalPlan := (roleSites true .general17).remainder Caller.prefixed.route
def halfPlan := stepPlan 14 finalPlan

theorem final_suffix (path : ActionPath 0 7 finalPlan es) :
    (cutCall 14 es).before 0 = [] ∧ ActionPath 0 7 halfPlan (cutCall 14 es).rest := by
  exact path.step (level := .silent) (by decide +kernel) .prefixed 1

theorem half_suffix (path : ActionPath 0 7 halfPlan es) (valid : (cutCall 15 es).Valid 15) :
    (cutCall 15 es).tokens 0 = [] ∧
    ∀ q ∈ (cutCall 15 es).rest, quietAt 0 7 q.letter = true := by
  obtain ⟨q,seen,num,eq⟩ := valid.event (cut_inside _ _) (by decide) 0
  have quiet : Extent.silent.siteOK 7 q.letter = true := by rw [num];decide +kernel
  refine ⟨eq.trans ((path.calls q seen).effect quiet .prefixed 1),?_⟩
  apply plan_letters (path.more (l := 15) (next := Caller.prefixed.route.drop 22)
    (by decide +kernel) (by decide)).order
  decide +kernel

theorem RecordedRole.clean_finals (source : ActionSource table obj setup w device)
    (init : Started input)
    (lifted : PrefixRoute (monitored table obj setup w device) (decode table point) input)
    (run : RecordedRole (monitored table obj setup w device) (decode table point) input true parts)
    (kind : input.api.kind = .general17)
    (before : marks (secondary .prefixed k) suffix = []) :
    ∃ z, FinalSamples.Source (monitored table obj setup w device) (decode table point) input z ∧
      suffix ++ parts.tail = z.window.all ∧ z.window.Clean (secondary .prefixed k) := by
  obtain ⟨_,_,_,_,_,_,_,_,a,path,visit,_,rfl⟩ := run
  rw [kind] at visit ⊢
  let es := frameEvents (decode table point) 7 a path
  let rest := (sections (roleSites true .general17) es).last.rest
  have order : Follows prefixed.plan es :=
    (library 7).certified (frame_control source.boundary visit)
  have pair : LabelsIn [14,15] rest := last_accumulator order
  have ⟨poly,more⟩ := cut_call (l := 14) (ids := [15]) (es := rest) pair
  have half := (cut_call (l := 15) (ids := []) (es := (cutCall 14 rest).rest) more).1
  have full : ActionPath 0 7 Caller.prefixed.route es :=
    ⟨lifted visit,source.reached visit 0⟩
  obtain ⟨early,seq⟩ := final_suffix (full.remaining (parent_sections true .general17))
  obtain ⟨clear,after⟩ := half_suffix seq half
  have subset := ((section_members (roleSites true .general17) es).2.2.2.2.2.2.more 14).more 15
  have endPart := source.quiet init visit (fun _ h => subset _ (.inr h)) after .prefixed k
  refine ⟨_,⟨_,_,_,_,_,_,_,_,_,_,suffix,visit,poly,half,rfl⟩,
    (final_samples_order suffix rest).symm,?_,?_⟩
  · change marks _ (suffix ++ (cutCall 14 rest).before 0) = []
    rw [early,List.append_nil,before]
  change marks _ ((cutCall 15 (cutCall 14 rest).rest).tokens 0 ++ _) = []
  rw [clear,List.nil_append]
  exact endPart

theorem SessionRole.clean_finals (source : ActionSource table obj setup w device)
    (init : Started input)
    (lifted : PrefixRoute (monitored table obj setup w device) (decode table point) input)
    (run : SessionRole (monitored table obj setup w device) (decode table point) input true parts)
    (kind : input.api.kind = .general17) (k : Nat) :
    ∃ z, FinalSamples.Source (monitored table obj setup w device) (decode table point) input z ∧
      parts.tail = z.window.all ∧ z.window.Clean (secondary .prefixed k) := by
  obtain ⟨_,_,_,_,reader,_,_,_,rfl⟩ := run
  cases reader with
  | singleRotation eq => rw [kind] at eq; contradiction
  | fused eq => rw [kind] at eq; contradiction
  | @prefixed _ win _ raw last =>
    exact raw.clean_finals source init lifted kind (last.2.clean source reader_tracks.2.1 .prefixed k).2

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
