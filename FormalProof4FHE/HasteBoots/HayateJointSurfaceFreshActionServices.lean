module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshActionRouter

@[expose] public section
/-! Build service scripts from single-call constructors that cannot record an extra operation. -/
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

/-- Selection of a silent result, one binding with the source label,
one independent digest, or an unrestricted interactive command. -/
inductive ActionBody (D : Type) : ActionRule → Type where
  | pure (r : D) : ActionBody D .idle
  | write {label : Bytes} (data : Bytes) (reply : Logged.Reply → D) :
      ActionBody D (.binding label)
  | hash (addr : Bytes) (reply : Logged.Reply → D) : ActionBody D .digest
  | interactive (script : Script D) : ActionBody D .general

def ActionBody.program : {rule : ActionRule} → ActionBody D rule → Script D
  | _, .pure r => .done r
  | _, @ActionBody.write _ label d reply => .step (.append label d) fun r => .done (reply r)
  | _, .hash a reply => .step (.hash a) fun r => .done (reply r)
  | _, .interactive code => code

theorem ActionBody.approved (body : ActionBody D rule) : rule.Approves body.program := by
  cases body with
  | pure => exact trivial
  | write => exact ⟨by simp [ActionRule.permits],fun _ => trivial⟩
  | hash => exact ⟨rfl,fun _ => trivial⟩
  | interactive => exact ActionRule.general_all _

inductive ServiceAction (α T : Type) (i j : Nat) (mem : Heap) (req : Request) where
  | reject
  | silent (ordinary : Cells.deferred i j = false) (result : Cells.Output i j mem req)
  | call (ordinary : Cells.deferred i j = false) (marked : reference (siteHooks i j) ≠ none)
      (body : ActionBody (Cells.Output i j mem req × T) (serviceRule i j))
  | port (verified : Cells.deferred i j = true) (marked : reference (siteHooks i j) ≠ none)
      (inner : Parents.monitored i = false) (left : Bool) (version : Version) (gates roots : Nat)
      (args : Call α) (reply : HayateFlow.Cursor → Cells.Output i j mem req × T)

def ServiceAction.asChoice : ServiceAction α T i j mem req → Choice α T i j mem req
  | .reject => .reject
  | .silent ordinary out => .silent ordinary out
  | .call ordinary marked body => .script ordinary marked body.program
  | .port h m p b v k n c f => .port h m p b v k n c f

theorem ServiceAction.legal (a : ServiceAction α T i j mem req) : ActionChoice a.asChoice := by
  cases a with
  | call _ _ body => exact body.approved
  | _ => exact trivial

structure SiteServices (α T : Type) where
  select : ∀ (i j : Nat), Base T → (mem : Heap) → (req : Request) → ServiceAction α T i j mem req
  payload : HayateRustUllbcResult.Payload

def SiteServices.services (s : SiteServices α T) : Services α T where
  select i j x m q := (s.select i j x m q).asChoice
  payload := s.payload

theorem SiteServices.compliant (s : SiteServices α T) : ActionServices s.services :=
  fun _ _ _ _ _ => ServiceAction.legal _

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
