module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCostPlan

@[expose] public section
/-! Bound query counts by the selected sites in the recorded event list. -/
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

/-- Each positive entry has a witness from the executed child or the selected
digest operation. All remaining covered sites have zero query cost. -/
def Charges (n i : Nat) (es : List (Line α (State α T))) :=
  ∀ q ∈ es, siteBudget i q.letter ≠ 0 →
    spent (issued n q.data.start q.data.stop) ≤ siteBudget i q.letter

theorem Charges.restrict (paid : Charges n i es) (sub : ∀ q ∈ ts, q ∈ es) :
    Charges n i ts := fun q h => paid q (sub q h)

theorem Charges.total (paid : Charges n i es) (events : ActionEvents n i es)
    (covers : ∀ q ∈ es, priced i q.letter = true) :
    spent (segmentTokens n es) ≤ eventBudget i es := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e t ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp covers
    have sub : ∀ q ∈ t, q ∈ e :: t := fun q h => List.mem_cons_of_mem _ h
    rw [segmentTokens,List.flatMap_cons,spent_append]
    apply Nat.add_le_add _ (ih (paid.restrict sub) (events.restrict sub) tail)
    by_cases zero : siteBudget i e.letter = 0
    · have free : Extent.bindings.siteOK i e.letter = true := by
        simpa only [priced,zero,bne_self_eq_false,Bool.false_or] using first
      have clean := (events e List.mem_cons_self).effect free .fused 1
      exact Nat.le_of_eq ((binding_spent clean).trans zero.symm)
    exact paid e List.mem_cons_self zero

theorem Charges.fixed (paid : Charges n i es) (run : ActionPath n i plan es)
    (valid : planAll (priced i) plan = true) (free : freeLoops i plan = true) :
    spent (segmentTokens n es) ≤ planBudget i plan :=
  (paid.total run.calls (plan_letters run.order valid)).trans (eventBudget.fixed run.order free)

theorem Charges.loop (paid : Charges n i es) (run : ActionPath n i plan es)
    (valid : planAll (priced i) plan = true)
    (only : ∀ j, siteBudget i j = if j = l then limit else 0)
    (count : (es.map (·.letter)).count l ≤ 32) :
    spent (segmentTokens n es) ≤ 32 * limit := by
  apply (paid.total run.calls (plan_letters run.order valid)).trans
  rw [eventBudget.repeated only]
  exact Nat.mul_le_mul_right _ count

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
