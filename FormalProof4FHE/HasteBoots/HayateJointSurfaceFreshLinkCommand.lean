module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCurrentCuts

@[expose] public section
/-! Recover the checkpoint and zero-length field request in an executed child script. -/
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
open HayateRustGkr (multiplicities expanded childName childContext sourceName)
open HayateTypedInput (marker basis)
open Caller.Messages (enter)
variable {body : Script D} {next : Logged.Reply → Script D} {ops : List Token}
    {result₀ : D} {control : HayateFlow.Cursor}

/-- These requests determine the exact logged token. In particular an
identity request has no sampled field elements. -/
inductive FixedToken : Token → Prop
  | message (label data : Bytes) : FixedToken (.append label data)
  | parent : FixedToken (.snapshot true)
  | fork (label context : Bytes) : FixedToken (.fork label context)
  | finish : FixedToken .finish
  | identity : FixedToken (.field HayateFlow.identity 0 [])

theorem FixedToken.unique {t : Token} (rigid : FixedToken term)
    (same : Logged.request t = Logged.request term)
    (step : HayateRustTokens.Event w init t last tags) : t = term := by
  cases rigid <;> cases step <;> simp only [Logged.request,Op.append.injEq,Op.fork.injEq,
    Op.snapshot.injEq,Op.field.injEq] at same <;> try contradiction
  all_goals try first | rfl | (obtain ⟨rfl,rfl⟩ := same; rfl)
  rename_i a m z _ _ _ h
  obtain ⟨rfl,rfl⟩ := same
  have empty : HayateStreamField.read w init.current HayateFlow.identity 0 =
      some (NativeFieldVector.initial (HayateFieldRequest.phase init.current
        HayateFlow.identity 0) 0) :=
    (HayateStreamField.result _ _ _).mpr ⟨0,rfl,rfl⟩
  rw [empty] at h
  cases h
  rfl

def FixedScript : List Token → Script D → Prop
  | [], .done _ => True
  | t :: ts, .step op next =>
    FixedToken t ∧ op = Logged.request t ∧ ∀ r, FixedScript ts (next r)
  | _, _ => False

theorem FixedScript.recorded (fixed : FixedScript ops body)
    (run : body.Returns w init result₀ last us tags) : us = ops := by
  induction run generalizing ops with
  | done =>
    cases ops <;> first | rfl | contradiction
  | step first _ _ _ rest ih =>
    cases ops with
    | nil => contradiction
    | cons t ts =>
      obtain ⟨rigid,same,more⟩ := fixed
      exact congrArg₂ List.cons (rigid.unique same first) (ih (more _))

def issueFixed : List Token → (List Logged.Reply → D) → Script D
  | [], respond => .done (respond [])
  | t :: ts, respond => .step (Logged.request t) fun r =>
      issueFixed ts fun rs => respond (r :: rs)

theorem issue_fixed (valid : ∀ t ∈ ops, FixedToken t) (respond : List Logged.Reply → D) :
    FixedScript ops (issueFixed ops respond) := by
  induction ops generalizing respond with
  | nil => exact trivial
  | cons t ts ih =>
    exact ⟨valid _ List.mem_cons_self,rfl,fun _ => ih
      (fun _ h => valid _ (List.mem_cons_of_mem _ h)) _⟩

theorem fixed_erase {p : Cells.Program T i j mem req} (ok : FixedScript ops p) :
    FixedScript ops p.erase := by
  induction p generalizing ops with
  | done d =>
    cases d
    cases ops <;> first | contradiction | exact trivial
  | step op next ih =>
    cases ops with
    | nil => contradiction
    | cons t ts => exact ⟨ok.1,ok.2.1,fun r => ih r (ok.2.2 _)⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
