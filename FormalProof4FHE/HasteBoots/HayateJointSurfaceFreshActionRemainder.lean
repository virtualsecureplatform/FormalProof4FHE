module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshActionClosed

@[expose] public section
/-! Use the verified residual role plan to rule out extra parent draws after the last product. -/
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

def RoleSites.remainder (r : RoleSites) (plan : HayateRustFlow.Plan) :=
  stepPlan r.last (stepPlan r.accumulator (stepPlan r.lookup (stepPlan r.product
    (stepPlan r.weights (stepPlan r.known (stepPlan r.header plan))))))

theorem ActionPath.remaining (path : ActionPath n i plan es)
    (check : sites.checked i plan = true) :
    ActionPath n i (sites.remainder plan) (sections sites es).last.rest := by
  simp only [RoleSites.checked,Bool.and_eq_true] at check
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩ := check
  have one := (path.step a .fused 0).2
  have two := (one.step b .fused 0).2
  have three := (two.step c .fused 0).2
  have four := (three.step d .fused 0).2
  have five := (four.step e .fused 0).2
  have six := (five.step f .fused 0).2
  exact (six.step g .fused 0).2

set_option maxHeartbeats 32000000 in
theorem role_tail_checked (b : Bool) (v : Entry) (ordinary : b = true → v ≠ .general17) :
    planAll (quietAt (sessionIndex b) (role b v))
      ((roleSites b v).remainder (parentPlan b v)) = true := by
  cases b <;> cases v <;> first | exact (ordinary rfl rfl).elim | decide +kernel

theorem RecordedRole.tail_clean (source : ActionSource table obj setup w device)
    (init : Started input)
    (run : RecordedRole (monitored table obj setup w device) (decode table point) input b parts)
    (ordinary : b = true → input.api.kind ≠ .general17) (ver : Version) (k : Nat) :
    marks (secondary ver k) parts.tail = [] := by
  obtain ⟨_,_,_,_,_,_,_,_,a,path,visit,_,rfl⟩ := run
  have parent := source.parent visit (fun h eq => (ordinary h eq).elim)
  have rem := parent.remaining (parent_sections b input.api.kind)
  have all := plan_letters rem.order (role_tail_checked b input.api.kind ordinary)
  have members := (section_members (roleSites b input.api.kind)
    (frameEvents (decode table point) (role b input.api.kind) a path)).2.2.2.2.2.2
  exact source.quiet init visit (fun _ h => members _ (.inr h)) all ver k

theorem SessionRole.tail_clean (source : ActionSource table obj setup w device)
    (init : Started input)
    (run : SessionRole (monitored table obj setup w device) (decode table point) input b parts)
    (ordinary : b = true → input.api.kind ≠ .general17) (ver : Version) (k : Nat) :
    marks (secondary ver k) parts.tail = [] := by
  obtain ⟨_,_,_,_,read,_,_,_,rfl⟩ := run
  cases read with
  | @singleRotation p x y _ raw _ last =>
    have after := (last.2.clean source reader_tracks.1 ver k).2
    change marks _ (y.after ++ p.tail) = []
    rw [marks_append,after,raw.tail_clean source init ordinary ver k,List.nil_append]
  | prefixed eq => exact (ordinary rfl eq).elim
  | singleKey _ raw _ _ | batchKey _ raw | fused _ raw =>
    exact raw.tail_clean source init ordinary ver k

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
