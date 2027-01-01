module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshActionDescent

@[expose] public section
/-! Certify ordinary traffic in the seven gaps of a role, including absent optional sites. -/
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

/-- The zero letter denotes an omitted section. A present site must
first occur in a mandatory singleton stage. -/
def afterSite (l : Nat) (plan : HayateRustFlow.Plan) :=
  if l = 0 then some plan else afterLabel l plan

def stepPlan (l : Nat) (plan : HayateRustFlow.Plan) :=
  (afterSite l plan).getD []

def stepOK (i l : Nat) (level : Extent) (plan : HayateRustFlow.Plan) :=
  (afterSite l plan).isSome && (l == 0 || beforeAll l (level.siteOK i) plan)

theorem ActionPath.step (path : ActionPath n i plan es) (ok : stepOK i l level plan = true)
    (ver : Version) (k : Nat) :
    level.Effect (secondary ver k) ((cutCall l es).before n) ∧
    ActionPath n i (stepPlan l plan) (cutCall l es).rest := by
  by_cases h : l = 0
  · subst l
    exact ⟨level.nil _,path⟩
  simp only [stepOK,afterSite,Bool.and_eq_true,beq_iff_eq,
    Bool.or_eq_true,h,ite_false,false_or] at ok
  refine ⟨path.before ok.2 ver k,?_⟩
  obtain ⟨rest,loc⟩ := Option.isSome_iff_exists.mp ok.1
  rw [stepPlan,afterSite,ite_eq_right h,loc]
  exact path.more loc h

def RoleSites.checked (r : RoleSites) (i : Nat) (plan : HayateRustFlow.Plan) :=
  let a := stepPlan r.header plan
  let b := stepPlan r.known a
  let c := stepPlan r.weights b
  let d := stepPlan r.product c
  let e := stepPlan r.lookup d
  let f := stepPlan r.accumulator e
  stepOK i r.header .silent plan &&
  stepOK i r.known .silent a &&
  stepOK i r.weights .bindings b &&
  stepOK i r.product .bindings c &&
  stepOK i r.lookup .bindings d &&
  stepOK i r.accumulator .bindings e &&
  stepOK i r.last .bindings f

structure Sections.Clean (n : Nat) (key : String) (s : Sections α T) : Prop where
  header : s.header.before n = []
  known : s.known.before n = []
  weights : marks key (s.weights.before n) = []
  product : marks key (s.product.before n) = []
  lookup : marks key (s.lookup.before n) = []
  accumulator : marks key (s.accumulator.before n) = []
  last : marks key (s.last.before n) = []

theorem ActionPath.sections_clean (path : ActionPath n i plan es)
    (check : sites.checked i plan = true) (ver : Version) (k : Nat) :
    Sections.Clean n (secondary ver k) (sections sites es) := by
  simp only [RoleSites.checked,Bool.and_eq_true] at check
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩ := check
  obtain ⟨header,path⟩ := path.step a ver k
  obtain ⟨known,path⟩ := path.step b ver k
  obtain ⟨weights,path⟩ := path.step c ver k
  obtain ⟨product,path⟩ := path.step d ver k
  obtain ⟨lookup,path⟩ := path.step e ver k
  obtain ⟨acc,path⟩ := path.step f ver k
  exact ⟨header,known,weights,product,lookup,acc,(path.step g ver k).1⟩

/-- Before the last two guards in the v17 path, the unrestricted
graph also admits extra duplicate-half challenges. The lifted path
uses the specialized sequence certificate. -/
def parentPlan (b : Bool) (v : Entry) : HayateRustFlow.Plan :=
  match b,v with
  | true,.general17 => Caller.prefixed.route
  | _,_ => (library (role b v)).plan

set_option maxHeartbeats 52000000 in
set_option maxRecDepth 80000 in
theorem parent_sections (b : Bool) (v : Entry) :
    (roleSites b v).checked (role b v) (parentPlan b v) = true := by
  cases b <;> cases v <;> decide +kernel

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
