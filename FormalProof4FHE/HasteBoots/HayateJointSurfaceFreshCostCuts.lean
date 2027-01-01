module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCostRequests

@[expose] public section
/-! Carry charges across the transcript cuts without charging the GKR child to its parent. -/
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

variable {D : Type} {plan : HayateRustFlow.Plan} {parts : RoleTokens} {b : Bool}
    {cuts : LookupCuts α T} {words : LookupTape} {f : Focus} {z : Window}
    {limit : Nat} {test : Nat → Bool} {rest : List (Line α (State α T))}
open HayateRustFlow (Accepts)
open HayateRustEntry (Entry)

theorem eventBudget.gap (l i : Nat) (es : List (Line α (State α T))) :
    eventBudget i (cutCall l es).gap ≤ eventBudget i es := by
  rw [cutCall]
  split
  · exact Nat.zero_le _
  induction es with
  | nil => exact Nat.le_refl _
  | cons e t ih =>
    rw [findCall]
    split
    · exact Nat.zero_le _
    exact Nat.add_le_add_left ih _

structure CostedPath (n i : Nat) (plan : HayateRustFlow.Plan)
    (es : List (Line α (State α T))) : Prop extends ActionPath n i plan es where
  paid : Charges n i es

theorem CostedPath.before (run : CostedPath n i plan es)
    (valid : beforeAll l (priced i) plan = true) (free : freeLoops i plan = true) :
    spent ((cutCall l es).before n) ≤ planBudget i plan := by
  apply Nat.le_trans _ ((eventBudget.gap l i es).trans (eventBudget.fixed run.order free))
  apply (run.paid.restrict (cut_gap l es)).total (run.calls.restrict (cut_gap l es))
  rw [cutCall]
  split
  · simp
  exact before_letters run.order valid

theorem CostedPath.pass (run : CostedPath n i plan es) (l : Nat)
    (found : (afterLabel l plan).isSome = true) (nz : l ≠ 0) :
    CostedPath n i (stepPlan l plan) (cutCall l es).rest := by
  obtain ⟨next,eq⟩ := Option.isSome_iff_exists.mp found
  rw [stepPlan,afterSite,ite_eq_right nz,eq]
  exact ⟨run.toActionPath.more eq nz,run.paid.restrict fun _ h => cut_inside _ _ _ (.inr h)⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
