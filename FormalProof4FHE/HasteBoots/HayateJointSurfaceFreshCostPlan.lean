module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowRecorded

@[expose] public section
/-! Charge a site once per event. In a fixed plan only the required stages can carry a positive charge. -/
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

/-- Upper bounds for the digest-producing calls in the stacked parent intervals.
A zero entry only applies at sites checked separately by the binding analysis. -/
def siteBudget : Nat → Nat → Nat
  | 61 => fun l => if l = 7 then 1 else 0
  | 62 => fun l => if l = 5 then 1 else 0
  | 77 | 91 => fun l => if l = 1 then 1 else 0
  | 90 => fun l => if l = 1 then 32 else if l = 2 then 1 else 0
  | 86 => fun l => if l = 1 then 33 else 0
  | 76 => fun l => if l = 2 then 33 * 32 else 0
  | 22 => fun l => if l = 3 then 1 else if l = 1 then 32 else 0
  | 24 => fun l => if l = 2 then 33 * 32 else if l = 17 then 32 else 0
  | _ => fun _ => 0

def priced (i l : Nat) := siteBudget i l != 0 || Extent.bindings.siteOK i l

def eventBudget (i : Nat) (t : List (Event D)) := (t.map fun e => siteBudget i e.letter).sum

def planBudget (i : Nat) (ps : HayateRustFlow.Plan) :=
  (ps.map fun p => (p.must.map (siteBudget i)).sum).sum

def freeLoops (i : Nat) (ps : HayateRustFlow.Plan) :=
  ps.all fun p => p.loop.all fun l => siteBudget i l == 0

theorem eventBudget.fixed {t : List (Event D)} (order : Follows plan t)
    (free : freeLoops i plan = true) : eventBudget i t ≤ planBudget i plan := by
  induction order with
  | nil => exact Nat.le_refl _
  | repeatCall _ hit _ ih =>
    have tail := ih free
    rw [freeLoops,List.all_cons,Bool.and_eq_true] at free
    have eq := beq_iff_eq.mp (List.all_eq_true.mp free.1 _ hit)
    simpa only [eventBudget,List.map_cons,List.sum_cons,eq,Nat.zero_add] using tail
  | advance _ hit _ ih =>
    rw [freeLoops,List.all_cons,Bool.and_eq_true] at free
    apply Nat.add_le_add _ (ih free.2)
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hit)

theorem eventBudget.repeated {t : List (Event D)}
    (only : ∀ j, siteBudget i j = if j = l then limit else 0) :
    eventBudget i t = (t.map (·.letter)).count l * limit := by
  induction t with
  | nil => simp [eventBudget]
  | cons e t ih =>
    change siteBudget i e.letter + eventBudget i t = _
    rw [only,ih,List.map_cons,List.count_cons]
    by_cases eq : e.letter = l
    · simp [eq,Nat.add_mul,Nat.add_comm]
    simp [eq]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
