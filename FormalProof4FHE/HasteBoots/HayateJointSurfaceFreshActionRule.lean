module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLookupGates

@[expose] public section
/-! Classify foreign transcript effects from the generated target and label operands. -/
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

/-- The bound concerns an individual foreign call. It allows a silent
result, so proving that a mandatory operation occurred is separate. -/
inductive ActionRule where
  | idle
  | binding (label : Bytes)
  | digest
  | general

def ActionRule.permits : ActionRule → Logged.Op → Bool
  | .general, _ => true
  | .binding label, .append a _ => label == a
  | .digest, .hash _ => true
  | _, _ => false

def ActionRule.next : ActionRule → ActionRule
  | .general => .general
  | _ => .idle

def ActionRule.Accepts : ActionRule → List Token → Prop
  | _, [] => True
  | rule, t :: ts => rule.permits (Logged.request t) = true ∧ rule.next.Accepts ts

def literalLabel : Expr → Option Bytes
  | .bytes ns => some (ns.map fun n => ⟨n % 256,Nat.mod_lt _ (by decide)⟩)
  | .named field =>
    if field == "pcs::matrix_weighted::whir::batchfold::projected::impl::RELATION_DOMAIN"
    then some (utf8 "hayate/prs/relation/v1") else none
  | _ => none

def bindingAt : List (List Expr) → ActionRule
  | [[_,arg,_]] =>
    match literalLabel arg with
    | some label => .binding label
    | none => .general
  | _ => .general

def transcriptTarget (name : String) :=
  let path := utf8 "helper::transcript::"
  (utf8 name).take path.length == path

def foreignRule (name : String) (args : List (List Expr)) : ActionRule :=
  if name == "helper::transcript::impl::append_message" then bindingAt args
  else if name == "helper::transcript::impl::is_classical" then .idle
  else if transcriptTarget name || name == "sumcheck::packed::challenge_pair"
    then .general
  else if name == "pcs::utils::hash::impl::output_reset" ||
      name == "pcs::utils::hash::impl::output_reset<Blake3Hash>" ||
      name == "digest::digest::impl::digest" then .digest
  else .idle

def actionRule (i l : Nat) : ActionRule :=
  let site := (library i).sites l
  match site.target with
  | .foreign name => foreignRule name site.operands
  | .body _ => .general

def serviceRule (i j : Nat) :=
  match reference (siteHooks i j) with
  | some ref => actionRule i ref.letter
  | none => ActionRule.idle

theorem service_action (hit : reference (siteHooks i j) = some ref) :
    serviceRule i j = actionRule i ref.letter := by rw [serviceRule,hit]

theorem idle_nil (ok : ActionRule.idle.Accepts us) : us = [] := by
  cases us with
  | nil => rfl
  | cons t ts => exact Bool.noConfusion ok.1

theorem binding_tokens (ok : (ActionRule.binding label).Accepts us) :
    us = [] ∨ ∃ data, us = [.append label data] := by
  cases us with
  | nil => exact .inl rfl
  | cons t ts =>
    obtain ⟨permit,more⟩ := ok
    obtain rfl := idle_nil more
    cases t <;> simp [Logged.request,ActionRule.permits] at permit
    subst_vars
    exact .inr ⟨_,rfl⟩

theorem digest_tokens (ok : ActionRule.digest.Accepts us) :
    us = [] ∨ ∃ addr d, us = [.hash addr d] := by
  cases us with
  | nil => exact .inl rfl
  | cons t ts =>
    obtain ⟨permit,more⟩ := ok
    obtain rfl := idle_nil more
    cases t <;> simp [Logged.request,ActionRule.permits] at permit
    exact .inr ⟨_,_,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
