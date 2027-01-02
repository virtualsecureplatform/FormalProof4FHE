module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrClock

@[expose] public section
/-! Isolate the unmasked layer transcript from the intermediate algebra checks. -/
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
def PlainAlgebra (es : List (Line α (State α T))) :=
  ∀ e ∈ es, e.letter ∉ [7,8,9]

def followLayers : HayateRustFlow.Plan :=
  [⟨[11],[12]⟩,⟨[],[13]⟩,⟨[],[14]⟩,⟨[],[15]⟩,⟨[],[16]⟩,⟨[],[17]⟩,⟨[],[18]⟩,⟨[],[21]⟩]

def waitingLayers : HayateRustFlow.Plan := ⟨[7,8],[9,10]⟩ :: followLayers

theorem plain_layers (path : ActionPath n i waitingLayers es)
    (plain : PlainAlgebra es)
    (checks : beforeAll 15 (Extent.silent.siteOK i) followLayers = true) :
    ∃ q ∈ es, q.letter = 10 ∧
      (cutCall 15 es).before n = issued n q.data.start q.data.stop := by
  obtain ⟨order,calls⟩ := path
  unfold waitingLayers at order
  cases order with
  | repeatCall x hit =>
    have no := plain _ List.mem_cons_self
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit no
    exact (no (hit.imp_right Or.inl)).elim
  | @advance _ _ l tail x hit rest =>
    have no := plain _ List.mem_cons_self
    have num : l = 10 := by
      rcases List.mem_cons.mp hit with rfl | h
      · exact (no (by simp)).elim
      exact List.mem_singleton.mp h
    subst l
    have back : ActionPath n i followLayers tail :=
      ⟨rest,calls.restrict (fun _ h => List.mem_cons_of_mem _ h)⟩
    have closed : (cutCall 15 tail).before n = [] := back.before checks .fused 1
    refine ⟨_,List.mem_cons_self,rfl,?_⟩
    change issued n x.start x.stop ++ (cutCall 15 tail).before n = _
    rw [closed,List.append_nil]

set_option maxHeartbeats 18000000 in
theorem ActionPath.layers_event
    (path : ActionPath n (algebraFor v) (library (algebraFor v)).plan es)
    (plain : PlainAlgebra es) :
    ∃ q ∈ es, q.letter = 10 ∧
      ((lookupCuts es).tape n).layers = issued n q.data.start q.data.stop := by
  have ok := algebra_checks v
  simp only [algebraChecks,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,_⟩,_⟩,_⟩ := ok
  have after := (((path.step a .fused 1).2.step b .fused 1).2.step c .fused 1).2
  have wait : ActionPath n (algebraFor v) waitingLayers (lookupCuts es).top.rest := by
    cases v <;> exact after
  have inside := (lookup_members es).2.2.1
  obtain ⟨q,seen,eq,word⟩ := plain_layers wait (fun e h => plain e (inside _ (.inr h)))
    (by cases v <;> decide +kernel)
  exact ⟨q,inside _ (.inr seen),eq,word⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
