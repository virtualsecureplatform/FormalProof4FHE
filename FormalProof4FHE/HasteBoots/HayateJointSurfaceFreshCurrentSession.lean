module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshAlgebraDirect

@[expose] public section
/-! Locate selected role events on the still-open parent transcript. -/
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

/-- A stage is reached before the first port whenever the selected
event belongs to it. Repeated calls must leave the port index alone. -/
def priorCalls (i : Nat) (select : List Nat) (past : Bool) : HayateRustFlow.Plan → Bool
  | [] => true
  | p :: ps =>
    let width := (childTraffic i (p.must.headD 0)).ports
    (p.loop.all fun l => (childTraffic i l).ports == 0 &&
      (!past || !select.contains l)) &&
    (p.must.all fun l => (childTraffic i l).ports == width &&
      (!past || !select.contains l)) &&
    priorCalls i select (past || width != 0) ps

theorem prior_event {ls : List Nat}
    (order : Follows plan es) (seq : Across start es stop)
    (checked : priorCalls i ls ((written start).closed.length != n) plan = true)
    (steps : ∀ e ∈ es, (childTraffic i e.letter).Sync e.data.start e.data.stop)
    (seen : q ∈ es) (hit : q.letter ∈ ls) (first : n ≤ (written start).closed.length) :
    (written q.data.start).closed.length = n := by
  induction order generalizing start with
  | nil => cases seen
  | @repeatCall p ps l t x here tail ih =>
    cases seq
    have all := checked
    rw [priorCalls,Bool.and_eq_true,Bool.and_eq_true] at all
    have step := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all.1.1 l here)
    rcases List.mem_cons.mp seen with rfl | later
    · simpa [hit] using step.2
    have eq := (steps _ List.mem_cons_self).closed
    rw [beq_iff_eq.mp step.1,Nat.add_zero] at eq
    exact ih (by assumption) (by rw [eq];exact checked)
      (fun _ h => steps _ (List.mem_cons_of_mem _ h)) later (by rw [eq];exact first)
  | @advance p ps l t x here tail ih =>
    cases seq
    rw [priorCalls,Bool.and_eq_true,Bool.and_eq_true] at checked
    have step := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked.1.2 l here)
    rcases List.mem_cons.mp seen with rfl | later
    · simpa [hit] using step.2
    have eq := (steps _ List.mem_cons_self).closed
    rw [beq_iff_eq.mp step.1] at eq
    refine ih (by assumption) ?_ (fun _ h => steps _ (List.mem_cons_of_mem _ h)) later
      (by rw [eq]; exact first.trans (Nat.le_add_right _ _))
    rw [eq,show ∀ a b : Nat, n ≤ a → (a + b != n) = ((a != n) || b != 0) by
      intro a b h
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true,bne_iff_ne]
      omega]
    · exact checked.2
    exact first

set_option maxHeartbeats 42000000 in
theorem prior_roles (b : Bool) (v : Entry) :
    priorCalls (role b v) (roleSites b v).labels false (library (role b v)).plan = true := by
  cases b <;> cases v <;> decide +kernel

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
