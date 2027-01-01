module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshActionConsequences

@[expose] public section
/-! Certify the commands preceding a selected Rust call and continue on its exact residual plan. -/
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

def beforeAll (l : Nat) (test : Nat → Bool) : HayateRustFlow.Plan → Bool
  | [] => true
  | p :: ps => p.loop.all test &&
    (p.must == [l] || (p.must.all test && beforeAll l test ps))

theorem before_letters (order : Follows plan es) (safe : beforeAll l test plan = true) :
    ∀ q ∈ (findCall l es).gap, test q.letter = true := by
  induction order with
  | nil => simp [findCall]
  | repeatCall _ hit _ ih =>
    have check := safe
    rw [beforeAll,Bool.and_eq_true] at check
    rw [findCall]
    split
    · simp
    exact List.forall_mem_cons.mpr ⟨List.all_eq_true.mp check.1 _ hit,ih safe⟩
  | advance _ hit _ ih =>
    rw [beforeAll,Bool.and_eq_true,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at safe
    rw [findCall]
    split
    · simp
    rcases safe.2 with solo | ⟨yes,more⟩
    · rw [solo,List.mem_singleton] at hit; contradiction
    exact List.forall_mem_cons.mpr ⟨List.all_eq_true.mp yes _ hit,ih more⟩

theorem cut_gap (l : Nat) (es : List (Line α (State α T))) :
    ∀ q ∈ (cutCall l es).gap, q ∈ es := by
  rw [cutCall]
  split
  · simp
  induction es with
  | nil => simp [findCall]
  | cons e es ih =>
    rw [findCall]
    split
    · simp
    exact List.forall_mem_cons.mpr ⟨List.mem_cons_self, fun q mem =>
      List.mem_cons_of_mem _ (ih q mem)⟩

structure ActionPath (n i : Nat) (plan : HayateRustFlow.Plan)
    (es : List (Line α (State α T))) : Prop where
  order : Follows plan es
  calls : ActionEvents n i es

theorem ActionPath.before (path : ActionPath n i plan es)
    (valid : beforeAll l (level.siteOK i) plan = true) (ver : Version) (k : Nat) :
    level.Effect (secondary ver k) ((cutCall l es).before n) := by
  apply (path.calls.restrict (cut_gap l es)).effect _ ver k
  rw [cutCall]
  split
  · simp
  exact before_letters path.order valid

theorem ActionPath.more {next : HayateRustFlow.Plan} (path : ActionPath n i plan es)
    (loc : afterLabel l plan = some next) (nz : l ≠ 0) :
    ActionPath n i next (cutCall l es).rest := by
  refine ⟨?_,path.calls.restrict fun _ h => cut_inside _ _ _ (.inr h)⟩
  rw [cutCall,ite_eq_right nz]
  exact after_label path.order loc

theorem ActionPath.full (path : ActionPath n i plan es)
    (valid : planAll (level.siteOK i) plan = true) (ver : Version) (k : Nat) :
    level.Effect (secondary ver k) (segmentTokens n es) :=
  path.calls.effect (plan_letters path.order valid) ver k

def afterAll (l : Nat) (test : Nat → Bool) (plan : HayateRustFlow.Plan) :=
  match afterLabel l plan with
  | none => false
  | some tail => planAll test tail

theorem ActionPath.after (path : ActionPath n i plan es)
    (valid : afterAll l (level.siteOK i) plan = true) (nz : l ≠ 0) (ver : Version) (k : Nat) :
    level.Effect (secondary ver k) ((cutCall l es).after n) := by
  rw [afterAll] at valid
  split at valid
  · contradiction
  rename_i tail eq
  exact (path.more eq nz).full valid ver k

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
