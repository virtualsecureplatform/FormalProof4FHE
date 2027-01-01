module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshActionRule

@[expose] public section
/-! Verify the shape of all continuations independently of answers and the oracle. -/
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

def ActionRule.Approves {D : Type} (rule : ActionRule) : Script D → Prop
  | .done _ => True
  | .step op next => rule.permits op = true ∧ ∀ x, rule.next.Approves (next x)

theorem ActionRule.general_all (code : Script D) : ActionRule.general.Approves code := by
  induction code with
  | done => exact trivial
  | step _ _ ih => exact ⟨rfl,ih⟩

theorem ActionRule.Approves.accepts {body : Script D}
    (ok : rule.Approves body) (run : body.Returns w init result last us tags) :
    rule.Accepts us := by
  induction run generalizing rule with
  | done => exact trivial
  | step _ _ _ _ _ ih => exact ⟨ok.1,ih (ok.2 _)⟩

theorem erase_approved {body : Cells.Program T i j mem req}
    (ok : rule.Approves body) : rule.Approves body.erase := by
  induction body generalizing rule with
  | done r => cases r; exact trivial
  | step _ _ ih => exact ⟨ok.1,fun x => ih x (ok.2 x)⟩

theorem storage_approved {body : Cells.Program T i j mem req}
    (ok : rule.Approves body) : rule.Approves (checkProgram body) := by
  induction body generalizing rule with
  | done r => cases r; exact trivial
  | step _ _ ih => exact ⟨ok.1,fun x => ih x (ok.2 x)⟩

def ActionChoice : Choice α T i j mem req → Prop
  | .script _ _ p => (serviceRule i j).Approves p
  | _ => True

def ActionMethod (i j : Nat) : Logged.Method α T → Prop
  | .script code => (serviceRule i j).Approves code
  | _ => True

def ActionServices (svc : Services α T) :=
  ∀ i j x mem req, ActionChoice (svc.select i j x mem req)

def ActionRouter (table : Router α T) :=
  ∀ i j x mem req, ActionMethod i j (table.select i j x mem req)

theorem ActionChoice.method (ok : ActionChoice choice) (x : Base T) :
    ActionMethod i j (choice.method x) := by
  cases choice with
  | script => exact erase_approved ok
  | _ => exact trivial

theorem ActionChoice.protect (ok : ActionChoice choice) : ActionChoice (checkChoice choice) := by
  cases choice with
  | script => exact storage_approved ok
  | _ => exact trivial

theorem ActionChoice.at_port (ok : ActionChoice choice) (read : PortReader α) :
    ActionChoice (atPort read choice) := by
  cases choice with
  | port => rw [atPort]; split <;> exact trivial
  | _ => exact ok

theorem pure_action (f : PureFn) :
    ActionChoice (pureChoice (α := α) (T := T) f i j mem req) := by
  unfold pureChoice
  split
  · cases f mem req.values <;> exact trivial
  exact trivial

theorem layout_action (choice : Choice α T i j mem req) :
    ActionChoice (scopedLayout choice) := by
  cases choice with
  | silent => rw [scopedLayout]; split <;> exact trivial
  | _ => exact trivial

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
