module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshActionEvents

@[expose] public section
/-! Check which private methods can emit nothing, only ordinary bindings, or also digest records. -/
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

inductive Extent where
  | silent
  | bindings
  | digests

/-- These are candidate summaries. The check below visits every loop
and every required alternative in each candidate's accepted plan. -/
def Extent.methods : Extent → List Nat
  | .silent => [28,35,36,39,40,41,42,45,46,52,53,54,56,57,60,63,72]
  | .bindings => [28,35,36,39,40,41,42,45,46,47,49,52,53,54,55,56,57,60,63,66,72,73,80,85,87]
  | .digests => [28,35,36,37,39,40,41,42,45,46,47,49,52,53,54,55,56,57,60,61,62,63,66,72,
      73,76,77,80,85,86,87,90,91]

def ordinaryBinding (label : Bytes) :=
  (mark (secondary .fused 1) (.append label [])).isNone &&
  (mark (secondary .prefixed 1) (.append label [])).isNone

def Extent.foreign : Extent → ActionRule → Bool
  | _, .idle => true
  | .silent, _ => false
  | _, .binding label => ordinaryBinding label
  | .digests, .digest => true
  | _, _ => false

def Extent.siteOK (level : Extent) (i l : Nat) : Bool :=
  match ((library i).sites l).target with
  | .foreign _ => level.foreign (actionRule i l)
  | .body j => level.methods.contains j

def planAll (test : Nat → Bool) (plan : HayateRustFlow.Plan) : Bool :=
  plan.all fun p => (p.loop ++ p.must).all test

theorem plan_letters {D : Type} {t : List (Event D)} {test : Nat → Bool}
    (order : Follows plan t) (ok : planAll test plan = true) :
    ∀ e ∈ t, test e.letter = true := by
  induction order with
  | nil => simp
  | repeatCall _ hit _ ih =>
    have yes := ok
    rw [planAll,List.all_cons,Bool.and_eq_true] at yes
    exact List.forall_mem_cons.mpr ⟨List.all_eq_true.mp yes.1 _ (List.mem_append_left _ hit),
      ih ok⟩
  | advance _ hit _ ih =>
    rw [planAll,List.all_cons,Bool.and_eq_true] at ok
    exact List.forall_mem_cons.mpr ⟨List.all_eq_true.mp ok.1 _ (List.mem_append_right _ hit),
      ih ok.2⟩

set_option maxHeartbeats 72000000 in
set_option maxRecDepth 90000 in
theorem Extent.valid (level : Extent) : level.methods.all
    (fun i => planAll (level.siteOK i) (library i).plan) = true := by
  cases level <;> decide +kernel

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
